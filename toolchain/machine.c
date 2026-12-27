/* Translate one small ELF64 .text section into a Lean byte certificate.
   Read little-endian fields explicitly, without host struct casts, packed
   data, or dependence on the host compiler's <elf.h>. */
#include "internal.h"
#include "checked.h"
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

enum {
    EHDR=64, SHDR=64, SYM=24, PROGBITS=1, SYMTAB=2, STRTAB=3,
    RELA=4, NOBITS=8, REL=9, SHF_ALLOC=2, SHF_EXEC=4,
    MAX_OBJECT=4*1024*1024, MAX_CODE=1024, PATH_BUF=1100
};
struct bytes {
    const unsigned char *data;
    size_t size;
};
struct function {
    struct bytes code;
    const char *name;
};
static uint32_t little16(const unsigned char *p) {
    return (uint32_t)p[0] | (uint32_t)p[1]<<8;
}
static uint32_t little32(const unsigned char *p) {
    return little16(p) | little16(p+2)<<16;
}
static uint64_t little64(const unsigned char *p) {
    return little32(p) | (uint64_t)little32(p+4)<<32;
}
static struct bytes slice(struct bytes b,uint64_t pos,uint64_t n) {
    if (pos>b.size || n>b.size-pos) reject("ELF range outside object");
    return (struct bytes){b.data+pos,n};
}
static const unsigned char *section(struct bytes table,uint32_t index) {
    return slice(table,(uint64_t)index*SHDR,SHDR).data;
}
static struct bytes payload(struct bytes object,const unsigned char *sh) {
    return slice(object,little64(sh+24),little64(sh+32));
}
static struct bytes strings(struct bytes object,struct bytes table,uint32_t index) {
    const unsigned char *s=section(table,index);
    if (little32(s+4)!=STRTAB) reject("expected ELF string table");
    return payload(object,s);
}
static const char *name_at(struct bytes names,uint32_t pos) {
    if (pos>=names.size || !memchr(names.data+pos,0,names.size-pos))
        reject("invalid ELF name");
    return (const char *)names.data+pos;
}

static const char *function_name(struct bytes object,struct bytes table,
                                 const unsigned char *symbols,uint32_t text,size_t size) {
    struct bytes entries=payload(object,symbols);
    struct bytes names=strings(object,table,little32(symbols+40));
    if (little64(symbols+56)!=SYM || entries.size%SYM || entries.size<SYM ||
        entries.size>SYM*4096) reject("invalid ELF symbol table");
    const char *name=NULL;
    for (size_t pos=SYM;pos<entries.size;pos+=SYM) {
        const unsigned char *s=entries.data+pos;
        if (s[4]==3 || s[4]==4) continue;  /* local section and file metadata */
        if (name || s[4]!=0x12 || little16(s+6)!=text || little64(s+8) ||
            little64(s+16)!=size) reject("expected one global function covering .text");
        name=name_at(names,little32(s));
        if (strncmp(name,"cl_",3) || strlen(name)>=NAME_LEN) reject("invalid ELF function name");
        for (const unsigned char *p=(const unsigned char *)name;*p;++p)
            if (!cl_letter(*p) && !cl_digit(*p)) reject("invalid ELF function name");
    }
    if (!name) reject("missing ELF function");
    return name;
}

static struct function extract(struct bytes object) {
    const unsigned char *h=slice(object,0,EHDR).data;
    if (memcmp(h,"\177ELF\2\1\1",7) || little16(h+16)!=1 || little16(h+18)!=62 ||
        little32(h+20)!=1 || little16(h+52)!=EHDR || little16(h+58)!=SHDR)
        reject("expected little-endian x86-64 relocatable ELF");
    uint32_t count=little16(h+60);
    if (!count || count>4096) reject("invalid ELF section count");
    struct bytes table=slice(object,little64(h+40),(uint64_t)count*SHDR);
    struct bytes names=strings(object,table,little16(h+62));
    uint32_t text=0;
    const unsigned char *symbols=NULL;
    for (uint32_t i=1;i<count;++i) {
        const unsigned char *s=section(table,i);
        const char *name=name_at(names,little32(s));
        uint32_t type=little32(s+4);
        uint64_t flags=little64(s+8);
        if (type!=NOBITS) (void)payload(object,s);
        if (!strcmp(name,".text")) {
            if (text || type!=PROGBITS || flags!=(SHF_ALLOC|SHF_EXEC) || little64(s+16))
                reject("unexpected ELF .text section");
            text=i;
        } else if (flags&SHF_EXEC) reject("extra executable ELF section");
        if (type==SYMTAB) {
            if (symbols) reject("extra ELF symbol table");
            symbols=s;
        }
    }
    if (!text || !symbols) reject("missing .text or symbols");
    for (uint32_t i=1;i<count;++i) {
        const unsigned char *s=section(table,i);
        uint32_t type=little32(s+4);
        if ((type==REL || type==RELA) && little32(s+44)==text)
            reject("relocations in .text");
    }
    struct bytes code=payload(object,section(table,text));
    if (!code.size || code.size>MAX_CODE) reject("empty or oversized .text");
    return (struct function){code,function_name(object,table,symbols,text,code.size)};
}

static void path(char *buf,const char *dir,const char *file) {
    int n=snprintf(buf,PATH_BUF,"%s/%s",dir,file);
    if (n<0 || n>=PATH_BUF) reject("machine path too long");
}

void machine_check(const char *dir) {
    char obj[PATH_BUF],src[PATH_BUF],proof[PATH_BUF],tmp[PATH_BUF],log[PATH_BUF];
    path(obj,dir,"checked.o");
    path(src,dir,"Translation.lean");
    path(tmp,dir,"Candidate.lean");
    path(log,dir,"machine.log");
    path(proof,dir,"MachineProof.lean");
    FILE *in=fopen(obj,"rb");
    unsigned char *data=malloc(MAX_OBJECT);
    if (!in || !data) reject("cannot read ELF object");
    size_t size=fread(data,1,MAX_OBJECT,in);
    if (fgetc(in)!=EOF || ferror(in) || fclose(in)) reject("unreadable or oversized ELF object");
    struct function fn=extract((struct bytes){data,size});
    char *translation=read_text(src);
    /* Retain all declarations. Only the prior #print audit is omitted. */
    char *audit=strstr(translation,"\n#print axioms ");
    if (!audit) reject("missing scalar translation audit");
    *audit=0;
    FILE *f=fopen(tmp,"wx");
    if (!f) reject("cannot create machine proof");
    fputs("import Machine\n",f);
    fputs(translation,f);
    fputs("\nnamespace Translation\ndef bytes : List UInt8 := [",f);
    for (size_t i=0;i<fn.code.size;++i)
        fprintf(f,"%s0x%02x",i?", ":"",(unsigned)fn.code.data[i]);
    fprintf(f,"]\ntheorem machine : CLean.Machine.Certified src tokens ast native defs program "
              "\"%s\" bytes := by\n"
              "  refine ⟨verified, program[0], rfl, rfl, by decide, ?_⟩\n"
              "  intro ρ rax\n  rfl\nend Translation\n#print axioms Translation.machine\n",fn.name);
    if (ferror(f) || fclose(f)) reject("cannot write machine proof");
    free(translation);
    const char *cmd[]={tool("LEAN","lean"),"-j2","-s65536","-DwarningAsError=true",tmp,NULL};
    run(NULL,log,cmd);
    struct audits goals={0};
    expect(&goals,"Translation.machine");
    audit_log(tmp,log,&goals);
    if (rename(tmp,proof)) reject("cannot release machine proof");
    printf("Verified %s against all %zu bytes of .text\n",fn.name,fn.code.size);
    free(data);
}
