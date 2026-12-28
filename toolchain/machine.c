#include "internal.h"
#include "checked.h"
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

struct bytes {
    const unsigned char *data;
    size_t size;
};
static struct bytes slice(struct bytes b,uint64_t pos,uint64_t n) {
    if (!cl_room(pos,n,b.size)) reject("ELF range outside object");
    return (struct bytes){b.data+pos,n};
}

/* Translate an ELF64 .text section into a Lean byte certificate.
   Read little-endian fields explicitly, without host struct casts, packed
   data, or dependence on the host compiler's <elf.h>. */
enum {
    EHDR=64, SHDR=64, SYM=24, PROGBITS=1, SYMTAB=2, STRTAB=3,
    RELA=4, NOBITS=8, REL=9, SHF_ALLOC=2, SHF_EXEC=4,
    MAX_OBJECT=4*1024*1024, MAX_CODE=1024, MAX_UNIT=4096, PATH_BUF=1100, PHDR=56, PAGE_BYTES=512
};
struct function {
    struct bytes code;
    const char *name;
    size_t offset;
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

struct image {
    struct bytes object, code, entries, names;
    uint64_t address;
    uint32_t text, symtab;
};

struct unit {
    struct function symbols[MAX_DEFS];
    size_t count;
};

/* In a linked ELF, require the section's file bytes to agree with its
   advertised virtual address inside one executable PT_LOAD segment. */
static void mapping(struct bytes object,const unsigned char *text) {
    uint32_t count=little16(object.data+56);
    if (!count || count>4096 || little16(object.data+54)!=PHDR)
        reject("invalid program header table");
    struct bytes table=slice(object,little64(object.data+32),(uint64_t)count*PHDR);
    uint64_t address=little64(text+16),offset=little64(text+24),len=little64(text+32);
    if (!len || len>UINT64_MAX-address) reject("invalid linked text address");
    unsigned found=0;
    for (uint32_t i=0;i<count;++i) {
        const unsigned char *h=table.data+(size_t)i*PHDR;
        if (little32(h)!=1) continue;
        uint64_t start=little64(h+16),file=little64(h+8);
        uint64_t bytes=little64(h+32),mem=little64(h+40);
        if (bytes>mem || mem>UINT64_MAX-start) reject("invalid load segment");
        (void)slice(object,file,bytes);
        if (address>=start+mem || start>=address+len) continue;
        if (address<start || offset<file || address-start!=offset-file ||
            address+len>start+bytes || !(little32(h+4)&1))
            reject("inconsistent linked text mapping");
        ++found;
    }
    if (found!=1) reject("missing or ambiguous text mapping");
}

static struct image extract(struct bytes object,int linked) {
    const unsigned char *h=slice(object,0,EHDR).data;
    uint32_t type=little16(h+16);
    if (memcmp(h,"\177ELF\2\1\1",7) || little16(h+18)!=62 ||
        little32(h+20)!=1 || little16(h+52)!=EHDR || little16(h+58)!=SHDR ||
        (linked ? (type!=2 && type!=3) : type!=1))
        reject("unexpected little-endian x86-64 ELF type");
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
            if (text || type!=PROGBITS || flags!=(SHF_ALLOC|SHF_EXEC) || (!linked && little64(s+16)))
                reject("unexpected ELF .text section");
            text=i;
        } else if (!linked && (flags&SHF_EXEC)) reject("extra executable ELF section");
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
    const unsigned char *t=section(table,text);
    struct bytes code=payload(object,t);
    if (!code.size || (!linked && code.size>MAX_UNIT)) reject("empty or oversized .text");
    if (linked) mapping(object,t);
    struct bytes entries=payload(object,symbols);
    struct bytes stringsTable=strings(object,table,little32(symbols+40));
    if (little64(symbols+56)!=SYM || entries.size%SYM || entries.size<SYM ||
        entries.size>SYM*4096) reject("invalid ELF symbol table");
    for (size_t j=0;j<SYM;++j)
        if (entries.data[j]) reject("non-null ELF symbol zero");
    return (struct image){object,code,entries,stringsTable,little64(t+16),text,
                          (uint32_t)(symbols-table.data)/SHDR};
}

static void function_name(const char *name) {
    if (strncmp(name,"cl_",3) || strlen(name)>=NAME_LEN) reject("invalid ELF function name");
    for (const unsigned char *p=(const unsigned char *)name;*p;++p)
        if (!cl_letter(*p) && !cl_digit(*p)) reject("invalid ELF function name");
}

/* No linker-generated padding or unexamined instruction bytes between
   functions. Sort by section offset rather than trusting symbol order. */
static void collect(struct image obj,struct unit *unit,int multi) {
    for (size_t pos=SYM;pos<obj.entries.size;pos+=SYM) {
        const unsigned char *s=obj.entries.data+pos;
        if (s[4]==3 || s[4]==4) continue;
        uint64_t offset=little64(s+8),size=little64(s+16);
        if (s[4]!=0x12 || little16(s+6)!=obj.text ||
            (!multi && (unit->count || offset || size!=obj.code.size)))
            reject("expected one global function covering .text");
        if (!size || size>MAX_CODE || unit->count==MAX_DEFS) reject("machine function limit");
        const char *name=name_at(obj.names,little32(s));
        function_name(name);
        struct bytes bytes=slice(obj.code,offset,size);
        size_t k=unit->count++;
        while (k && unit->symbols[k-1].offset>offset) {
            unit->symbols[k]=unit->symbols[k-1];
            --k;
        }
        unit->symbols[k]=(struct function){bytes,name,offset};
    }
    if (!unit->count) reject("missing ELF function");
    size_t used=0;
    for (size_t i=0;i<unit->count;++i) {
        struct function f=unit->symbols[i];
        if (f.offset!=used) reject("gap or overlap in .text");
        for (size_t j=0;j<i;++j)
            if (!strcmp(f.name,unit->symbols[j].name)) reject("duplicate ELF function");
        used+=f.code.size;
    }
    if (used!=obj.code.size) reject("uncovered trailing .text");
}

static uint64_t compare_linked(struct image linked,const struct unit *unit) {
    uint64_t start=0;
    for (size_t i=0;i<unit->count;++i) {
        const struct function f=unit->symbols[i];
        unsigned found=0;
        for (size_t pos=SYM;pos<linked.entries.size;pos+=SYM) {
            const unsigned char *s=linked.entries.data+pos;
            if (strcmp(name_at(linked.names,little32(s)),f.name)) continue;
            uint64_t address=little64(s+8),size=little64(s+16);
            if (!i) start=address;
            if (s[4]!=0x12 || little16(s+6)!=linked.text || address<linked.address ||
                address<start || address-start!=f.offset || size!=f.code.size)
                reject("unexpected linked symbol: %s",f.name);
            struct bytes bytes=slice(linked.code,address-linked.address,size);
            if (memcmp(bytes.data,f.code.data,f.code.size))
                reject("changed linked bytes: %s",f.name);
            ++found;
        }
        if (found!=1) reject("missing or ambiguous linked symbol: %s",f.name);
    }
    return start-linked.address;
}

static void path(char *buf,const char *dir,const char *file) {
    int n=snprintf(buf,PATH_BUF,"%s/%s",dir,file);
    if (n<0 || n>=PATH_BUF) reject("machine path too long");
}

static struct bytes load(const char *obj,unsigned char **owner) {
    FILE *in=fopen(obj,"rb");
    *owner=malloc(MAX_OBJECT);
    if (!in || !*owner) reject("cannot read ELF object");
    size_t size=fread(*owner,1,MAX_OBJECT,in);
    if (fgetc(in)!=EOF || ferror(in) || fclose(in)) reject("unreadable or oversized ELF object");
    return (struct bytes){*owner,size};
}

static void dump(FILE *f,struct bytes bytes) {
    fputc('[',f);
    for (size_t i=0;i<bytes.size;++i)
        fprintf(f,"%s0x%02x",i?", ":"",(unsigned)bytes.data[i]);
    fputc(']',f);
}

/* Emit the entire ELF, not just the bytes selected by the C reader.
   A balanced tree of 512-byte pages keeps kernel reduction shallow. */
static void pages(FILE *f,struct bytes b,size_t first,size_t end) {
    if (end-first==1) {
        size_t stop=end*PAGE_BYTES;
        if (stop>b.size) stop=b.size;
        fputs("(.page 0x",f);
        while (stop>first*PAGE_BYTES) fprintf(f,"%02x",(unsigned)b.data[--stop]);
        fputs(")\n",f);
        return;
    }
    size_t mid=first+(end-first)/2;
    fprintf(f,"(.split %zu\n",mid);
    pages(f,b,first,mid);
    pages(f,b,mid,end);
    fputs(")\n",f);
}

static void witness(FILE *f,const char *name,const char *path,struct image img,size_t start) {
    fprintf(f,"def %s : CLean.Elf.Image := ⟨⟨%zu,\n",name,img.object.size);
    pages(f,img.object,0,(img.object.size+PAGE_BYTES-1)/PAGE_BYTES);
    fprintf(f,"⟩,%u,%u,%zu⟩\nrun_cmd CLean.Elf.reread %s.file \"%s\"\n",
            img.text,img.symtab,start,name,path);
}

static void elf_proof(FILE *f,struct image obj,const char *file,struct image linked,
                      const char *exe,size_t start) {
    fputs("set_option maxHeartbeats 32000000\nset_option maxRecDepth 65536\n",f);
    witness(f,"elfObject",file,obj,0);
    if (exe) witness(f,"elfLinked",exe,linked,start);
    fputs("theorem elf : elfObject.check false elfSymbols = true",f);
    if (exe) fputs(" ∧ elfLinked.check true elfSymbols = true",f);
    fputs(" := by decide +kernel\n",f);
}

static void single_proof(FILE *f,struct function fn) {
    fputs("\ndef bytes : List UInt8 := ",f);
    dump(f,fn.code);
    fprintf(f,"\ntheorem machine : CLean.Machine.Certified src tokens ast native defs program "
              "\"%s\" bytes := by\n"
              "  refine ⟨verified, program[0], rfl, rfl, by decide, ?_⟩\n"
              "  intro ρ rax\n  rfl\n",fn.name);
}

static void unit_proof(FILE *f,const struct unit *unit,struct bytes code) {
    fputs("set_option maxHeartbeats 16000000\nset_option maxRecDepth 65536\n",f);
    for (size_t i=0;i<unit->count;++i) {
        struct function fn=unit->symbols[i];
        fprintf(f,"def symbol%zu : CLean.X86.Symbol := ⟨\"%s\",",i,fn.name);
        dump(f,fn.code);
        fprintf(f,"⟩\ntheorem leaf%zu : CLean.X86.Agrees program[%zu] symbol%zu := by\n"
                  "  refine ⟨rfl,by decide,?_⟩\n"
                  "  intro ρ\n"
                  "  rw [← body%zu]\n"
                  "  prove_x86 %s\n",i,i,i,i,fn.name);
    }
    fputs("def textBytes : List Nat := ",f);
    dump(f,code);
    fputs("\ndef symbols : List CLean.X86.Symbol := [",f);
    for (size_t i=0;i<unit->count;++i) fprintf(f,"%ssymbol%zu",i?",":"",i);
    fputs("]\ntheorem machine : CLean.X86.Certified src tokens ast native defs termBytes program "
          "symbols textBytes :=\n  ⟨all_checked, rfl, ",f);
    for (size_t i=0;i<unit->count;++i) fprintf(f,"(.cons leaf%zu ",i);
    fputs(".nil",f);
    for (size_t i=0;i<unit->count;++i) fputc(')',f);
    fputs("⟩\n"
          "theorem machine_c17 (abi : CLean.CScalar.Rank) :\n"
          "    CLean.CScalar.Program abi program native ∧\n"
          "    ∀ f ∈ program, ∃ sym ∈ symbols, f.name = sym.name ∧\n"
          "      ∀ ρ, (CLean.X86.execute sym.bytes ρ).map "
          "(fun w => CLean.CScalar.convert abi w.toNat) =\n"
          "        CLean.CScalar.call abi f ρ := machine.c17 abi\n",f);
}

static void simd_proof(FILE *f,struct function fn,const char *kernel) {
    fputs("\ndef packedBytes : List Nat := ",f);
    dump(f,fn.code);
    fprintf(f,"\ntheorem machine : CLean.SIMD.Certified src emitted program "
              "\"%s\" \"%s\" packedBytes := by\n"
              "  refine ⟨verified, program[0], rfl, rfl, rfl, by decide, ?_⟩\n"
              "  prove_simd program %s %s_correct\n"
              "theorem rounded (a : Option Int) (h : CLean.Loop.Heap (Option Int)) "
              "(r : CLean.SIMD.Regs (Option Int)) :\n"
              "    CLean.SIMD.execute packedBytes CLean.Rounding.ops a h r =\n"
              "    some (CLean.Vector.run CLean.Rounding.ops (fun _ => a) %s 4 1 h) :=\n"
              "  CLean.SIMD.rounded (machine.equivalent (f := program[0]) rfl) a h r\n",
            kernel,fn.name,kernel,kernel,kernel);
}

static void copy_proof(FILE *f,struct function fn) {
    fputs("\ndef copyBytes : List Nat := ",f);
    dump(f,fn.code);
    fprintf(f,"\ntheorem machine : CLean.MachineCopy.Certified src emitted program "
              "\"%s\" \"%s\" copyBytes := by\n"
              "  refine ⟨verified, program[0], rfl, rfl, rfl, by decide, ?_⟩\n"
              "  exact CLean.MachineCopy.equivalent rfl rfl\n",fn.name,fn.name);
}

enum profile { SINGLE, UNIT, SIMD, COPY };

static void check(const char *dir,enum profile mode,int linked,const char *kernel) {
    static const char *const imports[]={"Machine","MachineUnit","MachineSIMD","MachineCopy"};
    static const char *const objects[]={"checked.o","checked.o","packed.o","copy.o"};
    char obj[PATH_BUF],src[PATH_BUF],proof[PATH_BUF],tmp[PATH_BUF],log[PATH_BUF];
    path(obj,dir,objects[mode]);
    path(src,dir,"Translation.lean");
    path(tmp,dir,"Candidate.lean");
    path(log,dir,"machine.log");
    path(proof,dir,"MachineProof.lean");
    unsigned char *data=NULL,*candidate=NULL;
    struct image image=extract(load(obj,&data),0);
    struct image executable={0};
    size_t offset=0;
    struct unit unit={0};
    collect(image,&unit,mode==UNIT);
    if (linked) {
        path(obj,dir,"candidate");
        executable=extract(load(obj,&candidate),1);
        offset=compare_linked(executable,&unit);
    }
    char *translation=read_text(src);
    /* Retain all declarations. Only the prior #print audit is omitted. */
    char *audit=strstr(translation,"\n#print axioms ");
    if (!audit) reject("missing translation audit");
    *audit=0;
    FILE *f=fopen(tmp,"wx");
    if (!f) reject("cannot create machine proof");
    fprintf(f,"import %s\nimport Elf\n",imports[mode]);
    fputs(translation,f);
    fputs("\nnamespace Translation\n",f);
    if (mode==COPY) copy_proof(f,unit.symbols[0]);
    else if (mode==SIMD) simd_proof(f,unit.symbols[0],kernel);
    else if (mode==UNIT) unit_proof(f,&unit,image.code);
    else single_proof(f,unit.symbols[0]);
    fputs("def elfSymbols : CLean.Elf.Symbols := ",f);
    if (mode==UNIT) fputs("symbols.map fun s => (s.name, s.bytes)\n",f);
    else fprintf(f,"[(\"%s\", %s)]\n",unit.symbols[0].name,
                 mode==COPY?"copyBytes":mode==SIMD?"packedBytes":"bytes.map UInt8.toNat");
    elf_proof(f,image,objects[mode],executable,linked?"candidate":NULL,offset);
    free(candidate);
    fputs("end Translation\n#print axioms Translation.elf\n#print axioms Translation.machine\n",f);
    if (mode==UNIT) fputs("#print axioms Translation.machine_c17\n",f);
    if (mode==SIMD) fputs("#print axioms Translation.rounded\n",f);
    if (ferror(f) || fclose(f)) reject("cannot write machine proof");
    free(translation);
    const char *cmd[]={tool("LEAN","lean"),"-j2","-s65536","-DwarningAsError=true",tmp,NULL};
    run(NULL,log,cmd);
    struct audits goals={0};
    expect(&goals,"Translation.elf");
    expect(&goals,"Translation.machine");
    if (mode==UNIT) expect(&goals,"Translation.machine_c17");
    if (mode==SIMD) expect(&goals,"Translation.rounded");
    audit_log(tmp,log,&goals);
    if (rename(tmp,proof)) reject("cannot release machine proof");
    for (size_t i=0;i<unit.count;++i)
        printf("Verified %s against all %zu bytes%s\n",unit.symbols[i].name,
               unit.symbols[i].code.size,linked?" and matched linked code":"");
    free(data);
}

void machine_check(const char *dir) { check(dir,SINGLE,0,NULL); }
void machine_unit(const char *dir,int linked) { check(dir,UNIT,linked,NULL); }

/* Specialize the first checked vector kernel, once per immutable header.
   The Lean proof separately checks its ABI, spans and allowed count. */
static void pack(const char *dir,const char *header,const char *probe,
                 const char *output,const char *kernel) {
    char src[PATH_BUF],wrapper[PATH_BUF],obj[PATH_BUF];
    path(src,dir,header);
    path(wrapper,dir,probe);
    path(obj,dir,output);
    char *contents=read_text(src);
    FILE *f=fopen(wrapper,"wx");
    if (!f) reject("cannot create SIMD probe");
    fputs(contents,f);
    free(contents);
    fprintf(f,"\n_Static_assert(sizeof(float)==4, \"32-bit float required\");\n"
              "void cl_packed4(const float *restrict x, float *restrict y, float a) {\n"
              "    %s(x, y, a, 4u);\n}\n",kernel);
    if (ferror(f) || fclose(f)) reject("cannot write SIMD probe");
    const char *cmd[]={backend(),"-std=c17","-ffp-contract=off","-O3","-msse2","-mno-avx",
        "-Wall","-Wextra","-Werror","-x","c","-c","-","-o",obj,NULL};
    run(wrapper,NULL,cmd);
}

static void kernel_name(char kernel[NAME_LEN],const char *spec) {
    size_t n=strlen(spec);
    if (n<6 || n-5>=NAME_LEN || strcmp(spec+n-5,"_spec")) reject("invalid kernel contract");
    memcpy(kernel,spec,n-5);
    kernel[n-5]=0;
    function_name(kernel);
}

static void compare_objects(const char *dir,const char *before,const char *after) {
    char original[PATH_BUF],generated[PATH_BUF];
    path(original,dir,before);
    path(generated,dir,after);
    require_equal(original,generated);
}

void machine_simd(const char *dir,const char *spec) {
    char kernel[NAME_LEN];
    kernel_name(kernel,spec);
    pack(dir,"input.c","input-packed.c","input-packed.o",kernel);
    pack(dir,"checked.h","packed.c","packed.o",kernel);
    compare_objects(dir,"input-packed.o","packed.o");
    check(dir,SIMD,0,kernel);
}

/* Preserve the public kernel's name while moving its inline implementation
   behind a wrapper. Build both variants from the captured headers. */
static void outline(const char *dir,const char *header,const char *probe,
                    const char *output,const char *kernel,int proc) {
    char src[PATH_BUF],wrapper[PATH_BUF],obj[PATH_BUF];
    path(src,dir,header);
    path(wrapper,dir,probe);
    path(obj,dir,output);
    char *contents=read_text(src);
    FILE *f=fopen(wrapper,"wx");
    if (!f) reject("cannot create outline wrapper");
    fprintf(f,"#define %s clean_inner\n",kernel);
    fputs(contents,f);
    free(contents);
    fprintf(f,"\n#undef %s\n",kernel);
    if (proc) {
        fputs("_Static_assert(sizeof(void *)==8, \"System V 64-bit pointers required\");\n",f);
        fprintf(f,"void %s(struct cl_state *s) { clean_inner(s); }\n",kernel);
    } else {
        fprintf(f,"void %s(unsigned char *restrict dst, const unsigned char *restrict src, unsigned n) {\n"
                  "    clean_inner(dst, src, n);\n}\n",kernel);
    }
    if (ferror(f) || fclose(f)) reject("cannot write outline wrapper");
    const char *cmd[]={tool("HOST_CC","gcc"),"-std=c17","-O2","-fno-tree-loop-distribute-patterns",
        "-Wall","-Wextra","-Werror","-x","c","-c","-","-o",obj,NULL};
    run(wrapper,NULL,cmd);
}

void prepare_copy(const char *dir,const char *spec) {
    char kernel[NAME_LEN];
    kernel_name(kernel,spec);
    outline(dir,"input.c","input-copy.c","input-copy.o",kernel,0);
    outline(dir,"checked.h","copy.c","copy.o",kernel,0);
    compare_objects(dir,"input-copy.o","copy.o");
}

void machine_copy(const char *dir,int linked) {
    compare_objects(dir,"input-copy.o","copy.o");
    check(dir,COPY,linked,NULL);
}

void prepare_proc(const char *dir,const char *symbol) {
    function_name(symbol);
    outline(dir,"input.c","input-entry.c","input-entry.o",symbol,1);
    outline(dir,"checked.h","entry.c","entry.o",symbol,1);
    compare_objects(dir,"input-entry.o","entry.o");
}

/* Supply exactly one procedure's linked code as data for a proof over
   its previously checked project module. The caller supplies the theorem. */
void procedure_bytes(FILE *sink,const char *dir,const char *symbol,const char *linked) {
    char obj[PATH_BUF];
    path(obj,dir,"entry.o");
    compare_objects(dir,"input-entry.o","entry.o");
    unsigned char *object=NULL,*exe=NULL;
    struct unit unit={0};
    struct image entry=extract(load(obj,&object),0);
    collect(entry,&unit,0);
    if (strcmp(unit.symbols[0].name,symbol)) reject("wrong procedure symbol");
    struct image executable=extract(load(linked,&exe),1);
    size_t offset=compare_linked(executable,&unit);
    dump(sink,unit.symbols[0].code);
    fprintf(sink,"\ndef elfSymbols : CLean.Elf.Symbols := [(\"%s\", entryCode)]\n",symbol);
    elf_proof(sink,entry,"entry.o",executable,"../Bytes/candidate",offset);
    fputs("#print axioms Release.elf\n",sink);
    free(exe);
    free(object);
}
