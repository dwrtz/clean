/* Generated for -c L and -c L.*R. L and R are nonempty LF-free
   literals. The existing verified short counters retain widths 1..5. */
static inline uint64_t q_possible(const unsigned char *p,const unsigned char *key,size_t a,size_t b) {
    uint8x16_t sa=vdupq_n_u8(key[a]),sb=vdupq_n_u8(key[b]);
    uint8x16_t m[4];
    if (1) {
        for (unsigned j=0;j<4;j++)
            m[j]=vandq_u8(vceqq_u8(vld1q_u8(p+16*j+a),sa),
                          vceqq_u8(vld1q_u8(p+16*j+b),sb));
    } else {
        uint8x16x4_t x=vld1q_u8_x4(p+a);
        uint8x16x4_t y=vld1q_u8_x4(p+b);
        for (unsigned j=0;j<4;j++)
            m[j]=vandq_u8(vceqq_u8(x.val[j],sa),vceqq_u8(y.val[j],sb));
    }
    if (1) {
        if (!vmaxvq_u8(vorrq_u8(vorrq_u8(m[0],m[1]),vorrq_u8(m[2],m[3])))) return 0;
        return short_mask((uint8x16x4_t){{m[0],m[1],m[2],m[3]}});
    }
    return vmaxvq_u8(vorrq_u8(vorrq_u8(m[0],m[1]),vorrq_u8(m[2],m[3])))!=0;
}

/* The overlapping head and tail cover the entire literal in this range. */
static inline int q_equal(const unsigned char *p,const unsigned char *key,size_t w) {
    if (1 && w>=8 && w<=16)
        return !memcmp(p,key,8) && !memcmp(p+(w-8),key+(w-8),8);
    return !memcmp(p,key,w);
}

/* n counts legal starts, excluding any incomplete suffix. Any adjacent
   negative blocks can be skipped without looking for line boundaries. */
static inline const unsigned char *q_find(const unsigned char *p,const unsigned char *end,
                                           const unsigned char *key,size_t w,size_t a,size_t b) {
    if ((size_t)(end-p)<w) return NULL;
    size_t n=(size_t)(end-p)-w+1;
    while (n>=64) {
        if (!1 && n>4096) __builtin_prefetch(p+4096,0,3);
        uint64_t hits=q_possible(p,key,a,b);
        if (1) {
            while (hits) {
                size_t j=(size_t)__builtin_ctzll(hits);
                if (q_equal(p+j,key,w)) return p+j;
                hits&=hits-1;
            }
        } else if (hits) {
            size_t j=0;
            while (j<64) {
                const unsigned char *s=memchr(p+a+j,key[a],64-j);
                if (!s) break;
                j=(size_t)(s-(p+a));
                if (p[j+b]==key[b] && q_equal(p+j,key,w)) return p+j;
                j++;
            }
        }
        n-=64;
        p+=64;
    }
    size_t j=0;
    while (j<n) {
        const unsigned char *s=memchr(p+a+j,key[a],n-j);
        if (!s) break;
        j=(size_t)(s-(p+a));
        if (q_equal(p+j,key,w)) return p+j;
        j++;
    }
    return NULL;
}

static size_t query_count(const unsigned char *p,size_t length,const struct search *s) {
    const struct piece *first=s->left.width ? &s->left : &s->right;
    size_t w=first->width;
    const unsigned char *key=(const unsigned char *)first->text;
    const unsigned char *end=p+length;
    size_t a=0,b=w-1;
    size_t total=0;
    while ((p=q_find(p,end,key,w,a,b))!=NULL) {
        const unsigned char *after=p+w;
        const unsigned char *stop=memchr(after,10,(size_t)(end-after));
        if (!s->left.width || q_find(after,stop ? stop : end,
                (const unsigned char *)s->right.text,s->right.width,0,s->right.width-1))
            total++;
        if (!stop) break;
        p=stop+1;
    }
    return total;
}

static int query_eligible(const struct search *s) {
    return s->count_only && s->right.form==LITERAL &&
        (s->left.width ? s->left.form==LITERAL && s->left.width>=6 : s->right.width>=6);
}
