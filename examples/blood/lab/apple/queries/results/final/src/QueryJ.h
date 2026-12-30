/* Generated column machine for uniformly ordered flat records. The
   speculative row boundary is checked, including for unselected rows.
   A failed batch has no observable side effects. */
#include <arm_neon.h>
enum { Q_ROWS=4 };

static inline unsigned q_first(uint8x16_t stop) {
    uint64_t bits=vget_lane_u64(vreinterpret_u64_u8(vshrn_n_u16(
                    vreinterpretq_u16_u8(stop),4)),0);
    return bits ? (unsigned)__builtin_ctzll(bits)/4 : 16;
}

static inline const char *q_string(const char *p,const char *end) {
    for (++p;end-p>=16;p+=16) {
        uint8x16_t v=vld1q_u8((const unsigned char *)p);
        uint8x16_t bad=vcgeq_u8(vsubq_u8(v,vdupq_n_u8(32)),vdupq_n_u8(95));
        uint8x16_t token=vorrq_u8(vceqq_u8(v,vdupq_n_u8(34)),vceqq_u8(v,vdupq_n_u8(92)));
        unsigned i=q_first(vorrq_u8(bad,token));
        if (i<16) return p[i]=='"' ? p+i+1 : NULL;
    }
    return quoted(p,end);
}

struct q_column {
    uint8x16_t key,mask;
    unsigned len,kind,needed;
};

/* Predict a record boundary but never assume that a brace ends a string. */
static inline const char *q_row_end(const char *p,const char *end,size_t hint) {
    if (0 && hint>=8 && (size_t)(end-p)>=hint+8) {
        const char *b=p+hint-8;
        unsigned i=q_first(vceqq_u8(vld1q_u8((const unsigned char *)b),vdupq_n_u8('}')));
        if (i<16) return b+i;
    }
    return memchr(p,'}',(size_t)(end-p));
}

static inline const char *q_record(const char *p,const char *end,int array) {
    p=skip(p+1,end);
    if (array) {
        if (p==end || *p!=',') return NULL;
        p=skip(p+1,end);
    }
    return p<end && *p=='{' ? p : NULL;
}

static int q_rows(const struct query *q,const struct layout *l,
                  const char **source,const char *end,struct buffer *out) {
    const char *p=*source;
    struct q_column program[MAX_FIELDS]={0};
    const uint8x16_t lanes={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};
    const char *last=NULL;
    for (unsigned i=0;i<l->count;i++) {
        struct span head=l->cols[i].prefix;
        if (head.n>16 || end-head.p<16) return 0;
        struct q_column *op=program+i;
        op->len=(unsigned)head.n;
        op->mask=vcltq_u8(lanes,vdupq_n_u8((unsigned char)head.n));
        op->key=vld1q_u8((const unsigned char *)head.p);
        const char *v=head.p+head.n;
        last=scalar(v,end);
        if (!last) return 0;
        op->kind=digit(*v) ? 1 : *v=='"' ? 2 : 0;
    }
    if (!last) return 0;
    size_t hint=(size_t)(last-p);
    for (unsigned k=0;k<q->count;k++) program[l->fields[k]].needed=1;
    char decimal[16];
    int len=snprintf(decimal,sizeof decimal,"%llu",(unsigned long long)q->threshold);
    if (len<=0 || len>15) return 0;
    unsigned filter=q->filter.n ? l->filter : MAX_FIELDS;
    if (filter<MAX_FIELDS && program[filter].kind!=1) return 0;
    struct span values[Q_ROWS][MAX_FIELDS];
    for (;;) {
        const char *cursor[Q_ROWS],*stop[Q_ROWS];
        unsigned chosen[Q_ROWS];
        for (unsigned j=0;j<Q_ROWS;j++) {
            cursor[j]=p;
            chosen[j]=1;
            if (j+1==Q_ROWS) break;
            stop[j]=q_row_end(p,end,hint);
            if (!stop[j] || !(p=q_record(stop[j],end,q->array))) return 0;
        }
        for (unsigned i=0;i<l->count;i++) {
            const struct q_column *op=program+i;
            uint8x16_t mismatch=vdupq_n_u8(0);
#pragma clang loop unroll(full)
            for (unsigned j=0;j<Q_ROWS;j++) {
                const char *s=cursor[j];
                if (end-s<32) return 0;
                uint8x16_t data=vld1q_u8((const unsigned char *)s);
                mismatch=vorrq_u8(mismatch,veorq_u8(data,op->key));
                cursor[j]+=op->len;
            }
            if (vmaxvq_u8(vandq_u8(mismatch,op->mask))) {
                /* Different whitespace still requires the identical key. */
                for (unsigned j=0;j<Q_ROWS;j++) {
                    struct span k;
                    const char *v=key_at(cursor[j]-op->len,end,i ? ',' : '{',&k);
                    if (!v || end-v<16 || !equal(k,l->cols[i].key)) return 0;
                    cursor[j]=v;
                }
            }
            const char *start[Q_ROWS];
            for (unsigned j=0;j<Q_ROWS;j++) start[j]=cursor[j];
            if (op->kind==1) {
#pragma clang loop unroll(full)
                for (unsigned j=0;j<Q_ROWS;j++) {
                    const char *v=start[j];
                    uint8x16_t data=vld1q_u8((const unsigned char *)v);
                    unsigned n=q_first(vcgeq_u8(vsubq_u8(data,vdupq_n_u8(48)),vdupq_n_u8(10)));
                    if (!n || n>15 || (n>1 && *v=='0')) return 0;
                    cursor[j]=v+n;
                    if (i==filter)
                        chosen[j]=(unsigned)(n==(unsigned)len ? memcmp(v,decimal,n)>=0
                                                               : n>(unsigned)len);
                }
            } else if (op->kind==2) {
                for (unsigned j=0;j<Q_ROWS;j++) {
                    if (*start[j]!='"' || !(cursor[j]=q_string(start[j],end))) return 0;
                }
            } else {
                for (unsigned j=0;j<Q_ROWS;j++)
                    if (!(cursor[j]=scalar(start[j],end))) return 0;
            }
            if (op->needed) {
                for (unsigned j=0;j<Q_ROWS;j++)
                    if (chosen[j]) values[j][i]=(struct span){start[j],(size_t)(cursor[j]-start[j])};
            }
        }
        const char *tail=cursor[Q_ROWS-1];
        if (tail==end || *tail!='}') return 0;
        for (unsigned j=0;j+1<Q_ROWS;j++) if (cursor[j]!=stop[j]) return 0;
        /* Defer every projection until the entire batch has validated. */
        const char *next=q_record(tail,end,q->array);
        if (!next) return 0;
        size_t mark=out->used;
        for (unsigned j=0;j<Q_ROWS;j++) {
            if (chosen[j] && !emit(out,q,l,values[j])) {
                out->used=mark;
                return 0;
            }
        }
        *source=p=next;
    }
}
