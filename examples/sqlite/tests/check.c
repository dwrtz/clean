/* Compare SQL results cell by cell. Resolve each complete SQLite API from
   its own local DSO, including prepare, bind and the column accessors. */
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "sqlite3.h"

#define API(F) F(libversion_number) F(open) F(close) F(shutdown) F(errmsg) F(prepare_v2) \
    F(bind_text) F(bind_text16) F(bind_blob) F(step) F(reset) F(finalize) \
    F(column_count) F(column_type) F(column_int64) F(column_double) \
    F(column_text) F(column_blob) F(column_bytes)

struct db {
    void *handle;
    const char *name;
    sqlite3 *conn;
    sqlite3_stmt *stmt;
#define FIELD(f) __typeof__(sqlite3_##f) *f;
    API(FIELD)
#undef FIELD
};

static const char *sql;
static unsigned long rows,cells;

static void fail(const char *where,const char *why) {
    fprintf(stderr,"%s: %s (row %lu)\n%s\n",where,why,rows,sql ? sql : "");
    exit(1);
}

static void checked(struct db *d,int rc) {
    if (rc!=SQLITE_OK) fail(d->name,d->conn ? d->errmsg(d->conn) : "no database");
}

static void load(struct db *d,const char *name) {
    d->name=name;
    d->handle=dlopen(name,RTLD_NOW|RTLD_LOCAL);
    if (!d->handle) fail(name,dlerror());
#define LOAD(f) do { \
    void *sym=dlsym(d->handle,"sqlite3_" #f); \
    if (!sym) fail(name,"missing sqlite3_" #f); \
    _Static_assert(sizeof sym==sizeof d->f,"unexpected dlsym ABI"); \
    memcpy(&d->f,&sym,sizeof sym); \
} while (0);
    API(LOAD)
#undef LOAD
    if (d->libversion_number()!=SQLITE_VERSION_NUMBER)
        fail(name,"library version differs from sqlite3.h");
}

static void unload(struct db *d) {
    checked(d,d->shutdown());
    if (dlclose(d->handle)) fail(d->name,dlerror());
}

static void prepare(struct db *pair,const char *query) {
    sql=query;
    for (struct db *d=pair;d<pair+2;++d) {
        const char *tail;
        checked(d,d->prepare_v2(d->conn,query,-1,&d->stmt,&tail));
        if (!d->stmt || *tail) fail(d->name,"expected one SQL statement");
    }
}

static int equal_cell(struct db *a,struct db *b,int col) {
    int type=a->column_type(a->stmt,col);
    if (type!=b->column_type(b->stmt,col)) return 0;
    switch (type) {
    case SQLITE_NULL: return 1;
    case SQLITE_INTEGER:
        return a->column_int64(a->stmt,col)==b->column_int64(b->stmt,col);
    case SQLITE_FLOAT: {
        double x=a->column_double(a->stmt,col),y=b->column_double(b->stmt,col);
        return memcmp(&x,&y,sizeof x)==0;
    }
    case SQLITE_TEXT:
    case SQLITE_BLOB: {
        const void *x=type==SQLITE_TEXT ? a->column_text(a->stmt,col) : a->column_blob(a->stmt,col);
        const void *y=type==SQLITE_TEXT ? b->column_text(b->stmt,col) : b->column_blob(b->stmt,col);
        int n=a->column_bytes(a->stmt,col);
        return n==b->column_bytes(b->stmt,col) && (!n || (x && y && memcmp(x,y,n)==0));
    }
    default: return 0;
    }
}

static void compare(struct db *pair) {
    struct db *a=pair,*b=pair+1;
    for (;;) {
        int x=a->step(a->stmt),y=b->step(b->stmt);
        if (x!=SQLITE_ROW && x!=SQLITE_DONE) fail(a->name,a->errmsg(a->conn));
        if (y!=SQLITE_ROW && y!=SQLITE_DONE) fail(b->name,b->errmsg(b->conn));
        if (x!=y) fail(b->name,"row count differs");
        if (x==SQLITE_DONE) break;
        int n=a->column_count(a->stmt);
        if (n!=b->column_count(b->stmt)) fail(b->name,"column count differs");
        for (int i=0;i<n;++i) {
            if (!equal_cell(a,b,i)) {
                int t=a->column_type(a->stmt,i),u=b->column_type(b->stmt,i);
                if (t==SQLITE_INTEGER && u==SQLITE_INTEGER)
                    fprintf(stderr,"column %d, expected %lld got %lld\n",i,
                            (long long)a->column_int64(a->stmt,i),
                            (long long)b->column_int64(b->stmt,i));
                else fprintf(stderr,"column %d, storage classes %d and %d\n",i,t,u);
                fail(b->name,"SQL result differs");
            }
            ++cells;
        }
        ++rows;
    }
    checked(a,a->reset(a->stmt));
    checked(b,b->reset(b->stmt));
}

static void finish(struct db *pair) {
    for (struct db *d=pair;d<pair+2;++d) {
        checked(d,d->finalize(d->stmt));
        d->stmt=NULL;
    }
}

static void query(struct db *pair,const char *text) {
    prepare(pair,text);
    compare(pair);
    finish(pair);
}

enum input { RAW, TEXT8, TEXT16 };

static void bound(struct db *pair,enum input kind,const void *s,int n) {
    for (struct db *d=pair;d<pair+2;++d) {
        int rc=kind==RAW ? d->bind_blob(d->stmt,1,s,n,SQLITE_TRANSIENT) :
               kind==TEXT16 ? d->bind_text16(d->stmt,1,s,n,SQLITE_TRANSIENT) :
               d->bind_text(d->stmt,1,s,n,SQLITE_TRANSIENT);
        checked(d,rc);
    }
    compare(pair);
}

/* CAST preserves the input bytes in a UTF-8 database, including malformed
   sequences, without asking sqlite3_bind_text to accept ill-formed UTF-8. */
static void raw_bytes(struct db *pair) {
    prepare(pair,"SELECT length(CAST(?1 AS TEXT)),typeof(length(CAST(?1 AS TEXT))),"
                 "length(?1),octet_length(CAST(?1 AS TEXT))");
    unsigned char s[1024];
    bound(pair,RAW,s,0);
    for (unsigned k=0;k<65536;++k) {
        s[0]=(unsigned char)(k>>8);
        s[1]=(unsigned char)k;
        if (k<256) bound(pair,RAW,s+1,1);
        bound(pair,RAW,s,2);
    }
    /* Include leading continuation runs, overlong encodings, all byte
       values in long runs, and zeros on either side of each vector seam. */
    for (unsigned c=0;c<256;++c) {
        memset(s,c,sizeof s);
        bound(pair,RAW,s,513);
    }
    for (int i=0;i<160;++i) {
        memset(s,'a',sizeof s);
        s[i]=(i&1) ? 0xf4 : 0x80;
        memset(s+i+1,0xbf,199);
        s[i+201]=0x80;
        for (int n=0;n<=202;++n) bound(pair,RAW,s,i+n);
        for (int j=i;j<i+202;j+=13) {
            unsigned char save=s[j];
            s[j]=0;
            bound(pair,RAW,s,513);
            s[j]=save;
        }
    }
    uint32_t state=17;
    for (int n=1;n<=(int)sizeof s;++n) {
        for (int i=0;i<n;++i) {
            state=1664525u*state+1013904223u;
            s[i]=(unsigned char)(state>>24);
        }
        bound(pair,RAW,s,n);
        for (int i=0;i<n;++i) if (!s[i]) s[i]=0xff;
        bound(pair,RAW,s,n);
    }
    finish(pair);
}

static void text(struct db *pair) {
    static const unsigned char utf8[]={'x',0xc3,0xa9,0xe2,0x82,0xac,0xf0,0x9f,0x98,0x80,0,'y'};
    static const uint16_t utf16[]={0xfeff,'x',0xe9,0x20ac,0xd83d,0xde00,0,'y'};
    static const unsigned char be[]={0xfe,0xff,0,0x41,0xd8,0x3d,0xde,0,0,0,0,0x7a};
    static const unsigned char le[]={0xff,0xfe,0x41,0,0x3d,0xd8,0,0xde,0,0,0x7a,0};
    bound(pair,TEXT8,utf8,0);
    bound(pair,TEXT8,utf8,sizeof utf8);
    bound(pair,TEXT16,utf16,sizeof utf16);
    bound(pair,TEXT16,be,sizeof be);
    bound(pair,TEXT16,le,sizeof le);
    unsigned char bytes[640];
    uint16_t units[640];
    memset(bytes,'z',sizeof bytes);
    for (int i=0;i<512;++i) {
        units[i]=(i%5==0) ? 0x65e5 : (uint16_t)'A';
        bound(pair,TEXT16,units,(i+1)*2);
        memcpy(bytes+i,utf8,sizeof utf8);
        bound(pair,TEXT8,bytes,i+10);
        bound(pair,TEXT8,bytes,i+12);
        bytes[i]='z';
    }
}

static void database(struct db *pair,const char *encoding,int raw) {
    for (struct db *d=pair;d<pair+2;++d) checked(d,d->open(":memory:",&d->conn));
    query(pair,encoding);
    query(pair,"CREATE TABLE corpus(v,stored AS (length(v)) STORED)");
    query(pair,"INSERT INTO corpus(v) VALUES(NULL),(0),(-9223372036854775808),"
               "(9223372036854775807),(-0.0),(1.23e-100),(1e308),(''),('123'),"
               "(x''),(x'0080c080'),(zeroblob(100001)),(char(0,65)),"
               "(char(233,8364,128512)),(char(65,769,0,66))");
    prepare(pair,"INSERT INTO corpus(v) VALUES(?1)");
    text(pair);
    finish(pair);
    query(pair,"INSERT INTO corpus(v) VALUES(printf('%.*c',131103,'x'))");
    query(pair,"CREATE INDEX by_length ON corpus(length(v))");
    query(pair,"SELECT rowid,v,typeof(v),stored,length(v),typeof(length(v)),"
               "octet_length(v),length(CAST(v AS TEXT)),length(CAST(v AS BLOB)),"
               "length(v||char(9731)) FROM corpus NOT INDEXED ORDER BY rowid");
    query(pair,"SELECT length(v),count(*),sum(stored) FROM corpus INDEXED BY by_length "
               "WHERE length(v) BETWEEN 0 AND 1024 GROUP BY length(v) ORDER BY length(v)");
    prepare(pair,"SELECT length(?1),typeof(length(?1)),octet_length(?1),length(?1||?1)");
    text(pair);
    int n=(1<<20)+31;
    unsigned char *large=malloc((size_t)n);
    if (!large) fail("test","out of memory");
    memset(large,'A',(size_t)n);
    bound(pair,TEXT8,large,n);
    large[n-2]=0;
    bound(pair,TEXT8,large,n);
    large[4096]=0;
    bound(pair,TEXT8,large,n);
    free(large);
    finish(pair);
    if (raw) raw_bytes(pair);
    for (struct db *d=pair;d<pair+2;++d) {
        checked(d,d->close(d->conn));
        d->conn=NULL;
    }
}

int main(int argc,char **argv) {
    if (argc<3) {
        fprintf(stderr,"usage: %s upstream.so candidate.so [candidate.so ...]\n",argv[0]);
        return 2;
    }
    struct db pair[2]={0};
    load(pair,argv[1]);
    for (int i=2;i<argc;++i) {
        rows=cells=0;
        load(pair+1,argv[i]);
        if (pair[0].step==pair[1].step) fail(argv[i],"expected independent SQLite libraries");
        database(pair,"PRAGMA encoding='UTF-8'",1);
        database(pair,"PRAGMA encoding='UTF-16le'",0);
        database(pair,"PRAGMA encoding='UTF-16be'",0);
        printf("%s matched %lu rows and %lu typed cells on SQLite %s\n",
               argv[i],rows,cells,SQLITE_VERSION);
        unload(pair+1);
    }
    unload(pair);
    return 0;
}
