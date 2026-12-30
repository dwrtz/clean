/* Single-worker diagnostic. Runs on the public compiler tree only.
   The partial walkers never participate in a correctness or speed vote. */
#include "command.h"
#include <dirent.h>
#include <fcntl.h>
#include <stddef.h>
#include <sys/attr.h>
#include <sys/vnode.h>
#include <sys/mman.h>
#include <sys/stat.h>

enum method { ENUM, OPEN, READ_ALL, BULK_ENUM, BULK_OPEN, BULK_READ, SIZED, POSITIONAL,
              FULL_PATH, MAP, M4, BLOOD, N };
static const char *names[]={"walk","open","read","bulk-walk","bulk-open","bulk-read",
    "bulk-sized","pread","path","map-touch","m4","blood"};
enum { CHUNK=256*1024, PAGE=16384, BUF=32768 };
static unsigned char buffer[CHUNK];
static char path[PATH_MAX]="compiler";
static size_t files,bytes,dirs;
static uint64_t paths;
static volatile unsigned char observed_page;

static void visit(int fd,size_t len,enum method mode);

static void entry(int dir,const char *name,int type,off_t size,size_t prefix,enum method mode) {
    if (name[0]=='.' || (type!=DT_REG && type!=DT_DIR)) return;
    size_t n=strlen(name);
    require(n && prefix+n+2<=sizeof path,"name");
    path[prefix]='/';
    memcpy(path+prefix+1,name,n+1);
    if (type==DT_DIR) {
        int sub=openat(dir,name,O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC);
        require(sub>=0,"open directory");
        visit(sub,prefix+1+n,mode);
        return;
    }
    ++files;
    uint64_t h=1;
    for (size_t i=0;i<prefix+n+1;i++) h=h*131+(unsigned char)path[i];
    paths+=h;
    if (mode==ENUM || mode==BULK_ENUM) return;
    int flags=O_RDONLY|O_NOFOLLOW|O_CLOEXEC|O_NONBLOCK;
    int fd=mode==FULL_PATH ? open(path,flags) : openat(dir,name,flags);
    require(fd>=0,"open file");
    if (mode==MAP) {
        struct stat st;
        require(!fstat(fd,&st) && st.st_size>=0,"file size");
        size_t length=(size_t)st.st_size;
        if (length) {
            unsigned char *s=mmap(NULL,length,PROT_READ,MAP_PRIVATE,fd,0);
            require(s!=MAP_FAILED,"map");
            for (size_t i=0;i<length;i+=PAGE) observed_page^=s[i];
            require(!munmap(s,length),"unmap");
        }
        bytes+=length;
    } else if (mode!=OPEN && mode!=BULK_OPEN) {
        off_t pos=0;
        while (mode!=SIZED || pos<size) {
            ssize_t k=mode==POSITIONAL ? pread(fd,buffer,CHUNK,pos)
                     : read(fd,buffer,mode==READ_ALL || mode==BULK_READ ? BUF : CHUNK);
            if (k<0 && errno==EINTR) continue;
            require(k>=0,"read");
            if (!k) break;
            bytes+=(size_t)k;
            pos+=k;
        }
        require(mode!=SIZED || pos==size,"short file");
    }
    require(!close(fd),"close file");
}

/* Darwin returns packed, four-byte aligned records, including the
   returned bitmap first. Never cast an unaligned record to this type. */
#pragma pack(push,4)
struct item {
    uint32_t length;
    attribute_set_t attrs;
    uint32_t error;
    attrreference_t name;
    uint32_t type;
    off_t size;
};
#pragma pack(pop)

static void bulk(int fd,size_t prefix,enum method mode) {
    struct attrlist ask={.bitmapcount=ATTR_BIT_MAP_COUNT,
        .commonattr=ATTR_BULK_REQUIRED|ATTR_CMN_ERROR|ATTR_CMN_OBJTYPE,
        .fileattr=ATTR_FILE_DATALENGTH};
    unsigned char *data=malloc(BUF);
    require(data!=NULL,"bulk buffer");
    for (;;) {
        int k=getattrlistbulk(fd,&ask,data,BUF,FSOPT_PACK_INVAL_ATTRS);
        require(k>=0,"getattrlistbulk");
        if (!k) break;
        size_t off=0;
        for (int i=0;i<k;i++) {
            struct item r={0};
            size_t fixed=offsetof(struct item,size);
            require(fixed<=BUF-off,"short record");
            memcpy(&r,data+off,fixed);
            require(r.length>=fixed && r.length<=BUF-off && !r.error &&
                    (r.attrs.commonattr&(ATTR_CMN_NAME|ATTR_CMN_OBJTYPE))==
                    (ATTR_CMN_NAME|ATTR_CMN_OBJTYPE),"invalid record");
            require(r.name.attr_dataoffset>=0,"negative offset");
            size_t at=offsetof(struct item,name)+(size_t)r.name.attr_dataoffset;
            if (r.type==VREG) {
                require(r.length>=sizeof r && at>=sizeof r,"short file record");
                memcpy(&r.size,data+off+fixed,sizeof r.size);
            }
            require(at>=fixed && at<r.length && r.name.attr_length &&
                    r.name.attr_length<=r.length-at && !data[off+at+r.name.attr_length-1],
                    "invalid name");
            require(r.type!=VREG || ((r.attrs.fileattr&ATTR_FILE_DATALENGTH) && r.size>=0),
                    "missing size");
            entry(fd,(char *)data+off+at,r.type==VREG ? DT_REG : r.type==VDIR ? DT_DIR : 0,
                  r.size,prefix,mode);
            off+=r.length;
        }
    }
    free(data);
    require(!close(fd),"close directory");
}

static void visit(int fd,size_t prefix,enum method mode) {
    ++dirs;
    if (mode>=BULK_ENUM && mode<=SIZED) { bulk(fd,prefix,mode); return; }
    DIR *d=fdopendir(fd);
    require(d!=NULL,"fdopendir");
    for (;;) {
        errno=0;
        struct dirent *e=readdir(d);
        if (!e) { require(!errno,"readdir"); break; }
        require(e->d_type!=DT_UNKNOWN,"unknown type");
        entry(fd,e->d_name,e->d_type,0,prefix,mode);
    }
    require(!closedir(d),"closedir");
}

int main(int argc,char **argv) {
    require(argc==2,"mode");
    for (int i=0;i<M4;i++) if (!strcmp(argv[1],names[i])) {
        int fd=open(path,O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC);
        require(fd>=0,"root");
        visit(fd,strlen(path),i);
        require(dirs==191 && files==2388,"tree changed");
        require(bytes==((i==ENUM || i==OPEN || i==BULK_ENUM || i==BULK_OPEN)
                         ? 0 : 103357273),"byte coverage");
        printf("%"PRIu64"\n",paths);
        return 0;
    }
    require(!strcmp(argv[1],"measure"),"unknown mode");
    set_cpu();
    const struct workload task={"compiler",TREE,{"-j1","-n","pub fn","compiler"}};
    struct observation ref=execute(&task,"../bin/rg",0,reference);
    char expected[64]={0};
    puts("round,position,mode,wall_ns,cpu_us,stdout_bytes");
    for (int r=-2;r<12;r++) for (int p=0;p<N;p++) {
        int a=(N+r+(p%2 ? (p+1)/2 : -p/2))%N;
        struct workload diag={"io",GREP,{names[a]}};
        const char *exe=a==BLOOD ? "../upstream/bgrep" : a==M4 ? "../m4/cgrep" : argv[0];
        struct observation o=execute(a>=M4 ? &task : &diag,exe,a==M4,observed);
        if (a>=M4) require(o.bytes==ref.bytes && !memcmp(observed,reference,o.bytes),"parity");
        else {
            require(o.bytes && o.bytes<sizeof expected,"path digest");
            if (!expected[0]) memcpy(expected,observed,o.bytes);
            require(o.bytes==strlen(expected) && !memcmp(expected,observed,o.bytes),"paths changed");
        }
        if (r>=0) printf("%d,%d,%s,%"PRIu64",%"PRIu64",%zu\n",r,p,names[a],o.wall_ns,o.cpu_us,o.bytes);
    }
    return 0;
}
