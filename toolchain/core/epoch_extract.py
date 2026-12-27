"""Typed profile of epoch publication, guarded lookups and the reclamation scan.

This is a small rejecting Clang 19 frontend. The probe and routing ASTs
must still agree with the checked M14 reader. The scan is interpreted over
a list of separately sampled slot values (never an atomic snapshot). The
scheduler, C11 to SC correspondence, allocator and mutexes are trusted.
"""
import json
from pathlib import Path

import clv
import mutex
from clv import require
from core import atomic_extract as ast
from core.atomic_extract import parts, ty, one, prefix, binary, cast, literal, no_op, match_decl


def parse(root, filename):
    raw = clv.run([clv.frontend.CLANG, *mutex.CC, "-Xclang", "-ast-dump=json",
                   "-fsyntax-only", "runtime/"+filename], root)
    return json.loads(raw)


def definition(nodes, name):
    return one([n for n in nodes if n["kind"]=="FunctionDecl" and n["name"]==name
                and any(c["kind"]=="CompoundStmt" for c in n.get("inner",[]))],
               "need exactly one definition of "+name)


# Other M14 bodies are compared modulo source locations and Clang's internal
# IDs. cm_create and grow have explicitly checked insertions, stripped before
# this comparison. In particular, the comparison pins the insertion points.
INHERITED = """
checked cm_create select_shard read_slot seek build_entry grow put_locked cm_put
release_chain cm_destroy apply_one cm_batch
""".split()
NEW = "cm_pin cm_unpin cm_lookup cm_get scan cm_collect".split()
EXTERNAL = {
    "aligned_alloc":"void *(unsigned long, unsigned long)", "malloc":"void *(unsigned long)",
    "free":"void (void *)", "abort":"void (void) __attribute__((noreturn))",
    "memset":"void *(void *, int, unsigned long)",
    "pthread_mutex_init":"int (pthread_mutex_t *, const pthread_mutexattr_t *)",
    **{"pthread_mutex_"+k:"int (pthread_mutex_t *)" for k in ("lock","unlock","destroy")}
}
GEN,GUARD,MAP,SHARD,WORD = "Generation *","CMGuard *","CMap *","Shard *","size_t"
ATOM = "_Atomic(size_t)"


class Unit:
    def __init__(self, tree, epoch):
        nodes = parts(tree,"TranslationUnitDecl")
        self.decls = {k:definition(nodes,k) for k in INHERITED + (NEW if epoch else [])}
        for name,signature in EXTERNAL.items():
            ds = [n for n in nodes if n["kind"]=="FunctionDecl" and n["name"]==name]
            require(ds and all(ty(n)==signature and
                    all(c["kind"]!="CompoundStmt" for c in n.get("inner",[])) for n in ds),
                    "unsupported external "+name)
            self.decls[name] = ds[-1]
        self.fields = {}
        layouts = {
            "CMRequest":[("key",WORD),("value",WORD),("put","bool")],
            "CMResult":[("value",WORD),("ok","bool")],
            "Cell":[("key",ATOM),("value",ATOM)],
            "CMap":[("count",WORD),("shards","Shard[]")],
            "Shard":[("root","_Atomic(Generation *)"),("lock","pthread_mutex_t"),("used",WORD)],
            "Generation":[("cap",WORD),("older",GEN),("slots","Cell[]")]
        }
        if epoch:
            layouts["CMGuard"] = [("stamp",ATOM),("owner",MAP)]
            layouts["CMap"][1:1] = [("clock",ATOM),("guards","CMGuard[256]")]
            layouts["Shard"].append(("owner",MAP))
            layouts["Generation"].insert(2,("retired",WORD))
        aligned = {("CMap","clock"),("CMGuard","stamp"),("Shard","root"),("Shard","lock")}
        for name,shape in layouts.items():
            rows = one([n["inner"] for n in nodes if n["kind"]=="RecordDecl"
                        and n.get("tagUsed")=="struct" and n.get("completeDefinition")
                        and [(x.get("name"),ty(x)) for x in n["inner"]]==shape],
                        "unexpected "+name+" record")
            for x in rows:
                require(x["kind"]=="FieldDecl" and not x.get("isBitfield"),"unsupported field")
                key = name,x["name"]
                attrs = parts(x,"FieldDecl",1 if key in aligned else 0)
                if attrs:
                    size, = parts(attrs[0],"AlignedAttr",1)
                    require(size.get("value")=="64","expected cache line alignment")
                self.fields[key] = x
        for name,s in {"memory_order_seq_cst":"5","memory_order_relaxed":"0","CM_BATCH_MAX":"64"}.items():
            c = one([c for n in nodes if n["kind"]=="EnumDecl" for c in n.get("inner",[])
                     if c.get("name")==name],"missing "+name)
            require(parts(c,"EnumConstantDecl",1,"int")[0].get("value")==s,"wrong "+name)
            self.decls[name] = c
        self.sc = self.decls["memory_order_seq_cst"]

    def canonical(self, name):
        # Bind local references in declaration order, others by the checked
        # global declaration or by (record,field). Do not drop casts or flags.
        ids = {x["id"]:key for key,x in {**self.fields,**self.decls}.items()}
        serial = len(ids)
        def visit(n):
            if not n:
                return ()
            if n["kind"] in ("ParmVarDecl","VarDecl"):
                ids[n["id"]] = len(ids)-serial
            meta = {}
            for k,v in n.items():
                if k in ("id","loc","range","inner","isUsed","isReferenced","previousDecl"):
                    continue
                if isinstance(v,dict) and "qualType" in v:
                    v = (v["qualType"],v.get("desugaredQualType"))
                if k in ("referencedDecl","referencedMemberDecl"):
                    identity = v["id"] if k=="referencedDecl" else v
                    require(identity in ids,"unresolved reference in "+name)
                    v = ids[identity]
                meta[k] = v
            return meta, [visit(c) for c in n.get("inner",[])]
        return visit(self.decls[name])


class Function(ast.Function):
    """Use the M14 typed operand checks with M15's signatures and fields."""
    def __init__(self, u, name, signature, params, count):
        self.decls,self.fields,self.mode = u.decls,u.fields,u.sc
        self.names = {}
        fn = self.decls[name]
        args = parts(fn,"FunctionDecl",len(params)+1,signature)
        require(fn.get("storageClass")==("static" if name in ("scan","grow") else None),
                "unexpected linkage for "+name)
        for x,(key,t) in zip(args[:-1],params,strict=True):
            parts(x,"ParmVarDecl",0,t)
            require(x["name"]==key,"wrong parameter in "+name)
            self.names[key] = x
        self.body = parts(args[-1],"CompoundStmt",count)

    def guard_field(self,node,field):
        arr = parts(node,"MemberExpr",1,ty(self.fields["CMGuard",field]))[0]
        require(node["isArrow"] is False and node["referencedMemberDecl"]==
                self.fields["CMGuard",field]["id"], "expected guard "+field)
        self.ref(self.index(arr,"CMap","guards","CMGuard","map"),"i")

    def counted(self,node,index,count,guards=True):
        start,hole,test,inc,body = parts(node,"ForStmt",5)
        require(hole=={},"unsupported for loop")
        literal(self.local(start,index,WORD),0,WORD)
        i,n = binary(test,"<","int")
        self.ref(i,index)
        if guards:
            literal(n,256,WORD)
        else:
            self.ref(self.member(value(n,WORD),"CMap","count"),"map")
        self.ref(prefix(inc,"++",WORD),index,False)
        return parts(body,"CompoundStmt",count)

    def mutex(self,node,op):
        call, = self.call(node,"checked","void")
        addr, = self.call(call,"pthread_mutex_"+op,"int")
        self.ref(self.member(prefix(addr,"&","pthread_mutex_t *"),"Shard","lock"),"s")

    def unsigned_atomic(self,node,op,t,num):
        addr,*rest = parts(node,"AtomicExpr",num,t)
        require(node["name"]=="__c11_atomic_"+op,"expected atomic "+op)
        if op!="init":
            match_decl(rest.pop(0),self.mode)
        return (prefix(addr,"&",ATOM+" *"),*rest)

    def read(self,node):
        g,k,o,trace = self.call(node,"read_slot","bool")
        self.ref(g,"g")
        self.ref(k,"key")
        self.ref(o,"out")
        literal(trace,1,"bool")


def value(node,t):
    return cast(node,"LValueToRValue",t)


def result(node):
    return parts(node,"ReturnStmt",1)[0]


def null_guard(node):
    paren = cast(result(node),"NullToPointer",GUARD)
    null = parts(paren,"ParenExpr",1,"void *")[0]
    require(null["castKind"]=="NullToPointer","expected null")
    literal(parts(null,"CStyleCastExpr",1,"void *")[0],0,"int")


def creation(unit):
    f = Function(unit,"cm_create","CMap *(size_t)",[("shards",WORD)],8)
    f.local(f.body[1],"map",MAP)
    field,initial = f.unsigned_atomic(f.body[4],"init","void",2)
    f.ref(f.member(field,"CMap","clock"),"map")
    literal(initial,1,WORD)
    init,bind = f.counted(f.body[5],"i",2)
    field,zero = f.unsigned_atomic(init,"init","void",2)
    f.guard_field(field,"stamp")
    literal(zero,0,WORD)
    owner,m = binary(bind,"=",MAP)
    f.guard_field(owner,"owner")
    f.ref(m,"map")
    loop = parts(f.body[6],"ForStmt",5)[4]
    rows = parts(loop,"CompoundStmt",5)
    f.local(rows[0],"s",SHARD)
    owner,m = binary(rows[3],"=",MAP)
    f.ref(f.member(owner,"Shard","owner"),"s")
    f.ref(m,"map")
    del rows[3]
    del f.body[4:6]


def retirement(unit):
    f = Function(unit,"grow","bool (Shard *, Generation *, size_t, size_t)",
                 [("s",SHARD),("old",GEN),("key",WORD),("value",WORD)],17)
    f.local(f.body[3],"next",GEN)
    tag,zero = binary(f.body[7],"=",WORD)
    f.ref(f.member(tag,"Generation","retired"),"next")
    literal(zero,0,WORD)
    store = f.body[12]
    addr,mode,new = parts(store,"AtomicExpr",3,"void")
    require(store["name"]=="__c11_atomic_store","expected root publication")
    f.ref(f.member(prefix(addr,"&","_Atomic(Generation *) *"),"Shard","root"),"s")
    match_decl(mode,unit.sc)
    f.ref(new,"next")
    no_op(f.body[13])
    old,block = parts(f.body[14],"IfStmt",2)
    f.ref(old,"old")
    assign,hook = parts(block,"CompoundStmt",2)
    tag,inc = binary(assign,"=",WORD)
    f.ref(f.member(tag,"Generation","retired"),"old")
    clock,step = f.unsigned_atomic(inc,"fetch_add",WORD,3)
    owner = f.member(clock,"CMap","clock")
    f.ref(f.member(value(owner,MAP),"Shard","owner"),"s")
    literal(step,1,WORD)
    no_op(hook)
    del f.body[14]
    del f.body[7]


def pin(unit):
    f = Function(unit,"cm_pin","CMGuard *(CMap *)",[("map",MAP)],6)
    tls,early,load,hook,loop,fail = f.body
    hint = parts(tls,"DeclStmt",1)[0]
    parts(hint,"VarDecl",0,WORD)
    require(hint["name"]=="hint" and hint.get("tls")=="static" and
            hint.get("storageClass")=="static" and not hint.get("init"),"expected thread-local hint")
    f.names["hint"] = hint
    test,miss = parts(early,"IfStmt",2)
    f.zero(test,"map")
    null_guard(miss)
    clock, = f.unsigned_atomic(f.local(load,"epoch","const size_t"),"load",WORD,2)
    f.ref(f.member(clock,"CMap","clock"),"map")
    no_op(hook)
    index,ptr,init,attempt = f.counted(loop,"j",4)
    rem,width = binary(f.local(index,"i","const size_t"),"%",WORD)
    a,b = binary(parts(rem,"ParenExpr",1,WORD)[0],"+",WORD)
    f.ref(a,"hint")
    f.ref(b,"j")
    literal(width,256,WORD)
    slot = prefix(f.local(ptr,"slot",GUARD),"&",GUARD)
    f.ref(f.index(slot,"CMap","guards","CMGuard","map"),"i")
    literal(f.local(init,"empty",WORD),0,WORD)
    cas,won = parts(attempt,"IfStmt",2)
    cell,ptr,failure,epoch = f.unsigned_atomic(cas,"compare_exchange_strong","bool",5)
    f.ref(f.member(cell,"CMGuard","stamp"),"slot")
    f.ref(prefix(ptr,"&","size_t *"),"empty",False)
    match_decl(failure,unit.sc)
    f.ref(epoch,"epoch")
    save,hook,ret = parts(won,"CompoundStmt",3)
    dst,src = binary(save,"=",WORD)
    f.ref(dst,"hint",False)
    f.ref(src,"i")
    no_op(hook)
    f.ref(result(ret),"slot")
    null_guard(fail)


def unpin(unit):
    f = Function(unit,"cm_unpin","void (CMGuard *)",[("guard",GUARD)],1)
    check,clear = parts(f.body[0],"IfStmt",2)
    f.ref(check,"guard")
    stamp,zero = f.unsigned_atomic(clear,"store","void",3)
    f.ref(f.member(stamp,"CMGuard","stamp"),"guard")
    literal(zero,0,WORD)


def lookup(unit):
    f = Function(unit,"cm_lookup","bool (CMGuard *, size_t, size_t *)",
                 [("guard",GUARD),("key",WORD),("out","size_t *")],5)
    early,route,load,hook,ret = f.body
    test,miss = parts(early,"IfStmt",2)
    a,b = binary(test,"||","int")
    f.zero(a,"guard")
    f.zero(b,"key")
    ast.returned(miss,0)
    m,k = f.call(f.local(route,"s",SHARD),"select_shard",SHARD)
    f.ref(f.member(value(m,MAP),"CMGuard","owner"),"guard")
    f.ref(k,"key")
    f.atomic(f.local(load,"g",GEN),"root")
    no_op(hook)
    f.read(result(ret))


def transient(unit):
    f = Function(unit,"cm_get","bool (CMap *, size_t, size_t *)",
                 [("map",MAP),("key",WORD),("out","size_t *")],10)
    early,claim,guarded,route,lock,load,hook,read,unlock,ret = f.body
    test,miss = parts(early,"IfStmt",2)
    f.zero(test,"key")
    ast.returned(miss,0)
    m, = f.call(f.local(claim,"guard",GUARD),"cm_pin",GUARD)
    f.ref(m,"map")
    test,block = parts(guarded,"IfStmt",2)
    f.ref(test,"guard")
    lookup,drop,reply = parts(block,"CompoundStmt",3)
    g,k,o = f.call(f.local(lookup,"hit","const bool"),"cm_lookup","bool")
    f.ref(g,"guard")
    f.ref(k,"key")
    f.ref(o,"out")
    guard, = f.call(drop,"cm_unpin","void")
    f.ref(guard,"guard")
    f.ref(result(reply),"hit")
    del f.names["hit"]
    m,k = f.call(f.local(route,"s",SHARD),"select_shard",SHARD)
    f.ref(m,"map")
    f.ref(k,"key")
    f.mutex(lock,"lock")
    f.atomic(f.local(load,"g",GEN),"root")
    no_op(hook)
    f.read(f.local(read,"hit","const bool"))
    f.mutex(unlock,"unlock")
    f.ref(result(ret),"hit")


def scan(unit):
    f = Function(unit,"scan","size_t (CMap *)",[("map",MAP)],3)
    init,loop,ret = f.body
    limit = parts(f.local(init,"low",WORD),"ParenExpr",1,"unsigned long")[0]
    parts(limit,"IntegerLiteral",0,"unsigned long")
    require(limit["value"]==str(2**64-1),"expected SIZE_MAX sentinel")
    sample,hook,branch = f.counted(loop,"i",3)
    stamp, = f.unsigned_atomic(f.local(sample,"stamp","const size_t"),"load",WORD,2)
    f.guard_field(stamp,"stamp")
    no_op(hook)
    test,assign = parts(branch,"IfStmt",2)
    nonzero,less = binary(test,"&&","int")
    read,zero = binary(nonzero,"!=","int")
    active = f.ref(read,"stamp")+" ≠ "+literal(zero,0,WORD)
    x,y = binary(less,"<","int")
    earlier = f.ref(x,"stamp")+" < "+f.ref(y,"low")
    dst,src = binary(assign,"=",WORD)
    low = f.ref(dst,"low",False)
    changed = f.ref(src,"stamp")
    keep = f.ref(result(ret),"low")
    return f"""def step ({low} stamp : Nat) : Nat :=
  if {active} ∧ {earlier} then {changed} else {keep}

def floorStamp (samples : List Nat) : Nat :=
  samples.foldl step {limit["value"]}"""


def collection(unit):
    f = Function(unit,"cm_collect","size_t (CMap *)",[("map",MAP)],4)
    init,early,loop,ret = f.body
    literal(f.local(init,"freed",WORD),0,WORD)
    null,r = parts(early,"IfStmt",2)
    f.zero(null,"map")
    literal(result(r),0,WORD)
    shard,lock,load,branch,unlock = f.counted(loop,"i",5,guards=False)
    addr = prefix(f.local(shard,"s",SHARD),"&",SHARD)
    f.ref(f.index(addr,"CMap","shards","Shard","map"),"i")
    f.mutex(lock,"lock")
    read = f.local(load,"root",GEN)
    ptr,order = parts(read,"AtomicExpr",2,GEN)
    require(read["name"]=="__c11_atomic_load","expected locked root load")
    f.ref(f.member(prefix(ptr,"&","_Atomic(Generation *) *"),"Shard","root"),"s")
    match_decl(order,unit.decls["memory_order_relaxed"])
    cond,work = parts(branch,"IfStmt",2)
    root,has_older = binary(cond,"&&","int")
    f.ref(root,"root")
    f.ref(f.member(value(has_older,GEN),"Generation","older"),"root")
    least,first,traverse = parts(work,"CompoundStmt",3)
    map_arg, = f.call(f.local(least,"low","const size_t"),"scan",WORD)
    f.ref(map_arg,"map")
    head = prefix(f.local(first,"link","Generation **"),"&","Generation **")
    f.ref(f.member(head,"Generation","older"),"root")

    cond,body = parts(traverse,"WhileStmt",2)
    f.ref(prefix(value(cond,GEN),"*",GEN),"link")
    binding,choose = parts(body,"CompoundStmt",2)
    f.ref(prefix(value(f.local(binding,"g",GEN),GEN),"*",GEN),"link")
    test,release,skip = parts(choose,"IfStmt",3)
    tag,threshold = binary(test,"<","int")
    tag_field = value(tag,WORD)
    f.ref(f.member(tag_field,"Generation","retired"),"g")
    f.ref(threshold,"low")
    unlink,hook,free,inc = parts(release,"CompoundStmt",4)
    left,right = binary(unlink,"=",GEN)
    f.ref(prefix(left,"*",GEN),"link")
    f.ref(f.member(value(right,GEN),"Generation","older"),"g")
    no_op(hook)
    arg, = f.call(free,"free","void")
    f.ref(cast(arg,"BitCast","void *"),"g")
    f.ref(prefix(inc,"++",WORD),"freed",False)
    left,right = binary(parts(skip,"CompoundStmt",1)[0],"=","Generation **")
    f.ref(left,"link",False)
    f.ref(f.member(prefix(right,"&","Generation **"),"Generation","older"),"g")
    f.mutex(unlock,"unlock")
    f.ref(result(ret),"freed")
    # 'low' came from scan(map) and was never reassigned.
    return f"""def eligible (retired : Nat) (samples : List Nat) : Prop :=
  {tag_field["name"]} < floorStamp samples"""


def translate(unit,prior):
    creation(unit)
    retirement(unit)
    for name in INHERITED:
        require(unit.canonical(name)==prior.canonical(name),"changed M14 logic in "+name)
    pin(unit)
    lookup(unit)
    unpin(unit)
    transient(unit)
    return f"""namespace Epoch

-- Extracted from the individual SC samples in scan and the branch that
-- unlinks and frees a retired generation in cm_collect. The C loop has
-- exactly 256 iterations. These definitions also describe list prefixes.
{scan(unit)}

{collection(unit)}

end Epoch
"""


def extract(root: Path) -> str:
    return translate(Unit(parse(root,"epoch_map.c"),True),
                     Unit(parse(clv.ROOT,"atomic_map.c"),False))
