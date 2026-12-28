/* A jq fast path for projections and unsigned comparisons on uniformly
   ordered, flat records. The first record supplies the column layout.
   Validate all keys and values before releasing any output. */
#define _POSIX_C_SOURCE 200809L
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#ifdef __AVX2__
#include <immintrin.h>
#endif
#include "Query/checked.c"

enum { MAX_FIELDS=32 };
struct span { const char *p; size_t n; };
struct query {
    struct span filter,fields[MAX_FIELDS];
    uint64_t threshold;
    unsigned count;
    int array,raw,object;
};
struct column {
    struct span key,prefix;
#ifdef __AVX2__
    __m128i bytes;
    unsigned mask;
#endif
};
struct layout {
    struct column cols[MAX_FIELDS];
    unsigned count,filter,fields[MAX_FIELDS];
};
struct buffer { char *data; size_t size,used; };

static int equal(struct span x,struct span y) {
    return x.n==y.n && !memcmp(x.p,y.p,x.n);
}

static inline int space(char c) {
    return c==' ' || c=='\t' || c=='\r' || c=='\n';
}
static inline const char *skip(const char *p,const char *end) {
    while (p<end && space(*p)) ++p;
    return p;
}
static inline int digit(char c) {
    return (unsigned)(c-'0')<10;
}
static int letter(char c) {
    return (unsigned)(c-'a')<26 || (unsigned)(c-'A')<26 || c=='_';
}

/* The filter is a NUL-terminated command-line argument. */
static int take(const char **p,const char *word) {
    while (space(**p)) ++*p;
    size_t n=strlen(word);
    if (strncmp(*p,word,n)) return 0;
    *p+=n;
    return 1;
}
static int identifier(const char **p,struct span *key) {
    const char *s=*p;
    if (!letter(*s)) return 0;
    do ++*p; while (letter(**p) || digit(**p));
    *key=(struct span){s,(size_t)(*p-s)};
    return 1;
}

static uint64_t number(struct span v) {
    uint64_t x=0;
    for (size_t i=0;i<v.n;++i) x=cl_decimal(x,(unsigned char)v.p[i]);
    return x;
}

/* At most 15 decimal digits keeps both the C integer and jq number exact. */
static int parse(struct query *q,const char *flag,const char *p) {
    q->raw=!strcmp(flag,"-r");
    if (!q->raw && strcmp(flag,"-c")) return 0;
    q->array=take(&p,".[]");
    if (q->array && !take(&p,"|")) return 0;
    if (take(&p,"select")) {
        if (!take(&p,"(") || !take(&p,".") || !identifier(&p,&q->filter) ||
            !take(&p,">=")) return 0;
        while (space(*p)) ++p;
        const char *s=p;
        while (digit(*p)) ++p;
        if (p==s || p-s>15 || (*s=='0' && p-s>1)) return 0;
        q->threshold=number((struct span){s,(size_t)(p-s)});
        if (!take(&p,")") || !take(&p,"|")) return 0;
    }
    q->object=!q->raw && take(&p,"{");
    if (!q->object && !take(&p,".")) return 0;
    do {
        if (q->object) while (space(*p)) ++p;
        struct span key;
        if (q->count==MAX_FIELDS || !identifier(&p,&key)) return 0;
        for (unsigned i=0;i<q->count;++i) if (equal(q->fields[i],key)) return 0;
        q->fields[q->count++]=key;
    } while (q->object && take(&p,","));
    if (q->object && !take(&p,"}")) return 0;
    while (space(*p)) ++p;
    return !*p;
}

/* Scan from just after the opening quote. A signed comparison catches
   both control characters and non-ASCII bytes. Never load past EOF. */
static inline const char *quoted(const char *p,const char *end) {
#ifdef __AVX2__
    while (end-p>=32) {
        __m256i v=_mm256_loadu_si256((const __m256i *)p);
        /* Adding one wraps DEL to -128. A signed comparison against 33
           then flags DEL, control characters and all non-ASCII bytes. */
        __m256i control=_mm256_cmpgt_epi8(_mm256_set1_epi8(33),_mm256_add_epi8(v,_mm256_set1_epi8(1)));
        __m256i slash=_mm256_cmpeq_epi8(v,_mm256_set1_epi8('\\'));
        __m256i quote=_mm256_cmpeq_epi8(v,_mm256_set1_epi8('"'));
        unsigned bits=(unsigned)_mm256_movemask_epi8(
            _mm256_or_si256(control,_mm256_or_si256(quote,slash)));
        if (bits) {
            p+=__builtin_ctz(bits);
            return *p=='"' ? p+1 : NULL;
        }
        p+=32;
    }
#endif
    while (p<end) {
        unsigned char c=(unsigned char)*p++;
        if (c=='"') return p;
        if (c<32 || c>=127 || c=='\\') break;
    }
    return NULL;
}

static inline const char *scalar(const char *p,const char *end) {
    if (p==end) return NULL;
    if (*p=='"') return quoted(p+1,end);
    if (digit(*p)) {
        const char *s=p++;
        if (*s=='0') return p;
        while (p<end && digit(*p)) ++p;
        return p-s<=15 ? p : NULL;
    }
    if (end-p>=4 && (!memcmp(p,"true",4) || !memcmp(p,"null",4))) return p+4;
    if (end-p>=5 && !memcmp(p,"false",5)) return p+5;
    return NULL;
}

/* Consume the separator, quoted key and colon. The key excludes quotes. */
static const char *key_at(const char *p,const char *end,char sep,struct span *key) {
    p=skip(p,end);
    if (p==end || *p++!=sep) return NULL;
    p=skip(p,end);
    if (p==end || *p!='"') return NULL;
    const char *s=++p;
    p=quoted(p,end);
    if (!p) return NULL;
    *key=(struct span){s,(size_t)(p-s-1)};
    p=skip(p,end);
    if (p==end || *p++!=':') return NULL;
    return skip(p,end);
}

static unsigned find(const struct layout *l,struct span key) {
    for (unsigned i=0;i<l->count;++i) if (equal(l->cols[i].key,key)) return i;
    return l->count;
}

static int learn(struct layout *l,const struct query *q,const char *p,const char *end) {
    for (;;) {
        if (l->count==MAX_FIELDS) return 0;
        struct column *c=&l->cols[l->count];
        const char *v=key_at(p,end,l->count ? ',' : '{',&c->key);
        if (!v || find(l,c->key)!=l->count) return 0;
        c->prefix=(struct span){p,(size_t)(v-p)};
#ifdef __AVX2__
        if (c->prefix.n<=16 && end-p>=16) {
            c->bytes=_mm_loadu_si128((const __m128i *)p);
            c->mask=(1u<<c->prefix.n)-1;
        }
#endif
        ++l->count;
        p=scalar(v,end);
        if (!p) return 0;
        const char *tail=skip(p,end);
        if (tail==end) return 0;
        if (*tail=='}') break;
    }
    if (q->filter.n) {
        l->filter=find(l,q->filter);
        if (l->filter==l->count) return 0;
    }
    for (unsigned i=0;i<q->count;++i) {
        l->fields[i]=find(l,q->fields[i]);
        if (l->fields[i]==l->count) return 0;
    }
    return 1;
}

static inline const char *match(struct column *c,const char *p,const char *end,char sep) {
#ifdef __AVX2__
    if (c->mask && end-p>=16) {
        __m128i eq=_mm_cmpeq_epi8(c->bytes,_mm_loadu_si128((const __m128i *)p));
        if (((unsigned)_mm_movemask_epi8(eq)&c->mask)==c->mask) return p+c->prefix.n;
    } else
#endif
    if ((size_t)(end-p)>=c->prefix.n && !memcmp(p,c->prefix.p,c->prefix.n))
        return p+c->prefix.n;
    /* Whitespace can vary between records. Recheck the same key. */
    struct span key;
    const char *v=key_at(p,end,sep,&key);
    if (!v || !equal(c->key,key)) return NULL;
#ifdef __AVX2__
    /* Follow the most recent validated spelling when whitespace changes. */
    if (end-p>=16 && v-p<=16) {
        c->prefix=(struct span){p,(size_t)(v-p)};
        c->bytes=_mm_loadu_si128((const __m128i_u *)p);
        c->mask=(1u<<c->prefix.n)-1;
    }
#endif
    return v;
}

static inline int put(struct buffer *b,const char *s,size_t n) {
    if (n>b->size-b->used) return 0;
    memcpy(b->data+b->used,s,n);
    b->used+=n;
    return 1;
}

static int emit(struct buffer *out,const struct query *q,const struct layout *l,
                const struct span *values) {
    if (!q->object) {
        struct span v=values[l->fields[0]];
        if (q->raw && *v.p=='"') { ++v.p; v.n-=2; }
        return put(out,v.p,v.n) && put(out,"\n",1);
    }
    for (unsigned j=0;j<q->count;++j) {
        struct span v=values[l->fields[j]],key=q->fields[j];
        if (!put(out,j ? ",\"" : "{\"",2) || !put(out,key.p,key.n) ||
            !put(out,"\":",2) || !put(out,v.p,v.n)) return 0;
    }
    return put(out,"}\n",2);
}

#ifdef __AVX2__
/* Process four adjacent rows column by column to overlap independent
   loads. A brace inside a string may mispredict a boundary. Every field
   must still validate and end at the predicted closing brace before emit. */
enum { LANES=4 };
static const char *batch(const struct query *q,const struct layout *l,
                         const char *p,const char *end,struct buffer *out) {
    const char *cursor[LANES],*stop[LANES];
    struct span values[LANES][MAX_FIELDS];
    for (unsigned j=0;j<LANES;j++) {
        cursor[j]=p;
        p=memchr(p,'}',(size_t)(end-p));
        if (!p || end-p<3 || p[1]!=(q->array ? ',' : '\n') || p[2]!='{') return NULL;
        stop[j]=p;
        p+=2;
    }
    for (unsigned i=0;i<l->count;i++) {
        const struct column *c=&l->cols[i];
        if (!c->mask) return NULL;
        unsigned bad=0;
#pragma GCC unroll 4
        for (unsigned j=0;j<LANES;j++) {
            const char *s=cursor[j];
            if (end-s<32) return NULL; /* prefix and 16 digit probes */
            __m128i bytes=_mm_loadu_si128((const __m128i_u *)s);
            __m128i eq=_mm_cmpeq_epi8(c->bytes,bytes);
            bad|=~(unsigned)_mm_movemask_epi8(eq);
            cursor[j]=s+c->prefix.n;
        }
        if (bad&c->mask) return NULL;
        if (digit(*cursor[0])) {
#pragma GCC unroll 4
            for (unsigned j=0;j<LANES;j++) {
                const char *v=cursor[j];
                __m128i bytes=_mm_loadu_si128((const __m128i_u *)v);
                /* Wrapping addition maps ASCII digits to -128..-119.
                   The inverted 16-bit mask has bit 16 set (ctz is defined). */
                __m128i delta=_mm_add_epi8(bytes,_mm_set1_epi8(80));
                __m128i digits=_mm_cmpgt_epi8(_mm_set1_epi8(-118),delta);
                unsigned n=__builtin_ctz(~(unsigned)_mm_movemask_epi8(digits));
                if (!n || n>15 || (*v=='0' && n>1)) return NULL;
                cursor[j]=v+n;
                values[j][i]=(struct span){v,n};
            }
            continue;
        }
        if (*cursor[0]=='"') {
#pragma GCC unroll 4
            for (unsigned j=0;j<LANES;j++) {
                const char *v=cursor[j];
                if (*v!='"') return NULL;
                const char *a=quoted(v+1,end);
                if (!a) return NULL;
                cursor[j]=a;
                values[j][i]=(struct span){v,(size_t)(a-v)};
            }
            continue;
        }
#pragma GCC unroll 4
        for (unsigned j=0;j<LANES;j++) {
            const char *v=cursor[j];
            const char *a=scalar(v,end);
            if (!a) return NULL;
            cursor[j]=a;
            values[j][i]=(struct span){v,(size_t)(a-v)};
        }
    }
    for (unsigned j=0;j<LANES;j++) if (cursor[j]!=stop[j]) return NULL;
    for (unsigned j=0;j<LANES;j++) {
        if (q->filter.n) {
            struct span v=values[j][l->filter];
            if (!digit(*v.p)) return NULL;
            if (!cl_ge(number(v),q->threshold)) continue;
        }
        if (!emit(out,q,l,values[j])) return NULL;
    }
    return p;
}
#endif

static int run(const struct query *q,const char *p,const char *end,struct buffer *out) {
    struct layout l={0};
    struct span values[MAX_FIELDS];
    p=skip(p,end);
    if (q->array) {
        if (p==end || *p++!='[') return 0;
        p=skip(p,end);
        if (p<end && *p==']') return skip(p+1,end)==end;
    }
    if (p==end) return !q->array;
    if (!learn(&l,q,p,end)) return 0;
#ifdef __AVX2__
    for (;;) {
        size_t mark=out->used;
        const char *a=batch(q,&l,p,end,out);
        /* Roll back the whole batch before resuming the scalar parser.
           This also covers output capacity failures and mixed field types. */
        if (!a) { out->used=mark; break; }
        p=a;
    }
#endif
    for (;;) {
        for (unsigned i=0;i<l.count;++i) {
            const char *v=match(&l.cols[i],p,end,i ? ',' : '{');
            if (!v || !(p=scalar(v,end))) return 0;
            values[i]=(struct span){v,(size_t)(p-v)};
        }
        p=skip(p,end);
        if (p==end || *p++!='}') return 0;
        int selected=1;
        if (q->filter.n) {
            struct span v=values[l.filter];
            if (!digit(*v.p)) return 0;
            selected=cl_ge(number(v),q->threshold)!=0;
        }
        if (selected && !emit(out,q,&l,values)) return 0;
        p=skip(p,end);
        if (q->array) {
            if (p==end) return 0;
            if (*p==']') return skip(p+1,end)==end;
            if (*p++!=',') return 0;
            p=skip(p,end);
        } else if (p==end) return 1;
    }
}

static int fast(const struct query *q,const char *file) {
    if (!*file || *file=='-') return 0;
    int fd=open(file,O_RDONLY|O_NONBLOCK);
    if (fd<0) return 0;
    struct stat st;
    if (fstat(fd,&st) || !S_ISREG(st.st_mode) || st.st_size<=0 || st.st_size>INT32_MAX) {
        close(fd);
        return 0;
    }
    size_t size=(size_t)st.st_size;
    char *p=mmap(NULL,size,PROT_READ,MAP_PRIVATE,fd,0);
    close(fd);
    if (p==MAP_FAILED) return 0;
    struct buffer out={malloc(size+1),size+1,0};
    int ok=out.data && run(q,p,p+size,&out);
    munmap(p,size);
    if (ok && fwrite(out.data,1,out.used,stdout)!=out.used) ok=-1;
    free(out.data);
    if (ok<0 || (ok && fflush(stdout))) { perror("stdout"); return -1; }
    return ok;
}

int main(int argc,char **argv) {
    int strict=argc>1 && !strcmp(argv[1],"--strict-fast");
    if (strict) { --argc; ++argv; }
    struct query q={0};
    if (argc==4 && parse(&q,argv[1],argv[2])) {
        int result=fast(&q,argv[3]);
        if (result) return result<0 ? 1 : 0;
    }
    if (strict) {
        fputs("cjq: unsupported fast query or input\n",stderr);
        return 2;
    }
    argv[0]="jq";
    execvp("jq",argv);
    perror("jq");
    return 127;
}
