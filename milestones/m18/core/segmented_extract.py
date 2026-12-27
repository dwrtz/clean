"""Typed checker and Lean schedule extractor for the default M17 map.

Clang resolves macros, casts and bindings. Require the M16 protocol in
unchanged functions and at each site replacing free(g) with dispose(g).
Check all new address, allocation, probe and writer logic structurally.
The emitted arithmetic is over naturals. Bounds and coverage are separate
proof obligations, and the compiler and allocator remain trusted.
"""
from copy import copy, deepcopy
from pathlib import Path

import clv
from clv import require
from core import epoch_extract as epoch
from core import incremental_extract as inc
from core.atomic_extract import (parts, ty, one, prefix, binary, cast, literal,
                                no_op, match_decl, returned)
from core.epoch_extract import parse, definition, GEN, MAP, ATOM, SHARD, WORD, value, result
from core.incremental_extract import CELL, CONST, GEN_ATOM, RELAXED, SC, null, sizeof, paren

BLOCK, INIT, COPY = 1024, 64, 32
RELEASE = "release_chain cm_collect cm_destroy".split()
NEW = "cell read_slot seek build_entry reserve initialize begin transfer put_locked dispose".split()
INHERITED = [k for k in inc.INHERITED + inc.NEW if k not in NEW + RELEASE]


class Unit(epoch.Unit):
    """Check the prefix length and pointer directory along with M16's other records."""
    def __init__(self,tree):
        nodes = parts(tree,"TranslationUnitDecl")
        self.decls = {k:definition(nodes,k) for k in INHERITED + RELEASE + NEW}
        # Do not silently omit an extra entry point, global or assembly
        # declaration from the implementation. Included headers and ABI
        # are checked by the release and compiler, respectively.
        for node in nodes:
            loc = node.get("loc",{})
            if "includedFrom" in loc.get("expansionLoc",loc):
                continue
            kind = node["kind"]
            require(kind not in ("VarDecl","FileScopeAsmDecl"),"unsupported file-scope state")
            if kind=="FunctionDecl" and any(c["kind"]=="CompoundStmt" for c in node.get("inner",[])):
                require(node.get("name") in self.decls,"unexpected function definition")
        for name,signature in epoch.EXTERNAL.items():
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
            "CMGuard":[("stamp",ATOM),("owner",MAP)],
            "CMap":[("count",WORD),("clock",ATOM),("guards","CMGuard[256]"),("shards","Shard[]")],
            "Shard":[("root",GEN_ATOM),("lock","pthread_mutex_t"),("used",WORD),("owner",MAP),
                     ("next",GEN)],
            "Generation":[("cap",WORD),("older",GEN),("retired",WORD),
                          ("attached",WORD),("segments","Cell *[]")]
        }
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
        for name,s in {SC:"5",RELAXED:"0","CM_BATCH_MAX":"64"}.items():
            c = one([c for n in nodes if n["kind"]=="EnumDecl" for c in n.get("inner",[])
                     if c.get("name")==name],"missing "+name)
            require(parts(c,"EnumConstantDecl",1,"int")[0].get("value")==s,"wrong "+name)
            self.decls[name] = c
        self.sc = self.decls[SC]


class Function(inc.Function):
    def segment(self,node,base):
        array,index = parts(node,"ArraySubscriptExpr",2,CELL)
        self.field(cast(array,"ArrayToPointerDecay","Cell **"),base,"segments",False)
        return index

    def slot(self,node,base,idx,field):
        receiver, = parts(node,"MemberExpr",1,ATOM)
        require(node.get("isArrow") is True and
                node.get("referencedMemberDecl")==self.fields["Cell",field]["id"],
                "wrong segmented cell field")
        target,index = self.call(receiver,"cell",CELL)
        self.ref(target,base)
        self.ref(index,idx)

    def probe_start(self,capacity,start,key):
        self.field(self.local(capacity,"cap",CONST),"g","cap")
        k,cap = binary(self.local(start,"i",WORD),"%",WORD)
        self.ref(k,key)
        self.ref(cap,"cap")

    def probe_next(self,advance):
        wrap,reset = parts(advance,"IfStmt",2)
        advance_i,limit = binary(wrap,"==","int")
        self.ref(prefix(advance_i,"++",WORD),"i",False)
        self.ref(limit,"cap")
        dst,zero = binary(reset,"=",WORD)
        self.ref(dst,"i",False)
        literal(zero,0,WORD)

    def free(self,node):
        arg, = self.call(node,"free","void")
        return cast(arg,"BitCast","void *")


def canonical_release(unit,name,segmented):
    # Normalize exactly one direct dispose(g) (M17) or free((void*)g)
    # (M16) per function. Keep the argument, including all bindings. In
    # particular the outer free(map) in cm_destroy cannot stand in for it.
    u = copy(unit)
    u.decls = {**unit.decls,name:deepcopy(unit.decls[name])}
    target = u.decls["dispose" if segmented else "free"]

    def candidates(n):
        children = n.get("inner",[])
        if n.get("kind")=="CallExpr" and len(children)==2:
            fn,arg = children
            if fn.get("castKind")=="FunctionToPointerDecay":
                decl, = parts(fn,"ImplicitCastExpr",1)
                if decl.get("referencedDecl",{}).get("id")==target["id"]:
                    match_decl(decl,target)
                    parts(n,"CallExpr",2,"void")
                    if not segmented:
                        arg = cast(arg,"BitCast","void *")
                    if ty(arg)==GEN:
                        yield n,arg
        for child in children:
            yield from candidates(child)

    call,arg = one(list(candidates(u.decls[name])),"expected one generation disposal in "+name)
    call["inner"] = [arg]
    return u.canonical(name)


def dispose(unit):
    f = Function(unit,"dispose","void (Generation *)",[("g",GEN)],2)
    loop,release = f.body
    start,hole,test,advance,body = parts(loop,"ForStmt",5)
    require(hole=={},"unexpected loop declaration")
    literal(f.local(start,"j",WORD),0,WORD)
    index,limit = binary(test,"<","int")
    f.ref(index,"j")
    f.field(limit,"g","attached")
    f.ref(prefix(advance,"++",WORD),"j",False)
    f.ref(f.segment(value(f.free(body),CELL),"g"),"j")
    f.ref(f.free(release),"g")


def address(f,node,name,op):
    index,size = binary(node,op,WORD)
    return f.ref(index,name)+" "+op+" "+literal(size,BLOCK,WORD)


def cell(unit):
    f = Function(unit,"cell","Cell *(Generation *, size_t)",[("g",GEN),("i",WORD)],1)
    row,pos = parts(prefix(result(f.body[0]),"&",CELL),"ArraySubscriptExpr",2,"Cell")
    block = f.segment(value(row,CELL),"g")
    return address(f,block,"i","/"),address(f,pos,"i","%")


def read_slot(unit):
    f = Function(unit,"read_slot","bool (Generation *, size_t, size_t *, bool)",
                 [("g",GEN),("key",WORD),("out","size_t *"),("trace","bool")],5)
    guard,cap,start,loop,exhausted = f.body
    cond,short = parts(guard,"IfStmt",2)
    absent,zero = binary(cond,"||","int")
    f.zero(absent,"g")
    f.zero(zero,"key")
    returned(short,0)
    f.probe_start(cap,start,"key")
    init,hole,test,step,body = parts(loop,"ForStmt",5)
    require(hole=={},"unexpected loop declaration")
    f.ref(f.local(init,"left",WORD),"cap")
    left,bound = binary(test,"!=","int")
    f.ref(left,"left")
    literal(bound,0,WORD)
    f.ref(prefix(step,"--",WORD),"left",False)
    sample,empty,match,advance = parts(body,"CompoundStmt",4)
    ptr, = f.op(f.local(sample,"seen",CONST),"load",SC)
    f.slot(ptr,"g","i","key")
    vacant,miss = parts(empty,"IfStmt",2)
    f.zero(vacant,"seen")
    returned(miss,0)
    equal,found = parts(match,"IfStmt",2)
    seen,key = binary(equal,"==","int")
    f.ref(seen,"seen")
    f.ref(key,"key")
    hook,save,success = parts(found,"CompoundStmt",3)
    trace,ignored = parts(hook,"IfStmt",2)
    f.ref(trace,"trace")
    no_op(ignored)
    dst,load = binary(save,"=",WORD)
    f.ref(prefix(dst,"*",WORD),"out")
    ptr, = f.op(load,"load",SC)
    f.slot(ptr,"g","i","value")
    returned(success,1)
    f.probe_next(advance)
    returned(exhausted,0)


def seek(unit):
    f = Function(unit,"seek","size_t (Generation *, size_t)",[("g",GEN),("k",WORD)],3)
    cap,start,loop = f.body
    f.probe_start(cap,start,"k")
    *empty,body = parts(loop,"ForStmt",5)
    require(empty==[{}]*4,"expected unconditional probe")
    sample,match,advance = parts(body,"CompoundStmt",3)
    ptr, = f.op(f.local(sample,"key",CONST),"load")
    f.slot(ptr,"g","i","key")
    stop,reply = parts(match,"IfStmt",2)
    empty,same = binary(stop,"||","int")
    key,zero = binary(empty,"==","int")
    f.ref(key,"key")
    literal(zero,0,WORD)
    key,k = binary(same,"==","int")
    f.ref(key,"key")
    f.ref(k,"k")
    f.ref(result(reply),"i")
    f.probe_next(advance)


def build_entry(unit):
    f = Function(unit,"build_entry","void (Generation *, size_t, size_t)",
                 [("g",GEN),("k",WORD),("v",WORD)],3)
    slot,data,key = f.body
    g,probe = f.call(f.local(slot,"slot",CELL),"cell",CELL)
    f.ref(g,"g")
    g,k = f.call(probe,"seek",WORD)
    f.ref(g,"g")
    f.ref(k,"k")
    for stmt,field,name in [(data,"value","v"),(key,"key","k")]:
        dst,src = f.op(stmt,"store")
        inc.slot_field(f,dst,field)
        f.ref(src,name)


def reserve(unit):
    f = Function(unit,"reserve","Generation *(size_t)",[("oldcap",WORD)],12)
    limit,early,capacity,blocks,allocate,check,count,link,stamp,attach,hook,reply = f.body
    # maxcap = (SIZE_MAX - sizeof(Generation)) / sizeof(Cell)
    wide = "unsigned long"
    diff,cell = binary(f.local(limit,"maxcap",CONST),"/",wide)
    num,header = binary(paren(diff,wide),"-",wide)
    val = paren(num,wide)
    parts(val,"IntegerLiteral",0,wide)
    require(val["value"]==str(2**64-1),"wrong allocation limit")
    sizeof(header,"Generation")
    sizeof(cell,"Cell")
    guard,fail = parts(early,"IfStmt",2)
    cap,half = binary(guard,">","int")
    f.ref(cap,"oldcap")
    minus,two = binary(half,"/",WORD)
    maxcap,increment = binary(paren(minus),"-",WORD)
    f.ref(maxcap,"maxcap")
    literal(increment,1,WORD)
    literal(two,2,WORD)
    null(result(fail))

    cond,larger,first = parts(f.local(capacity,"cap",CONST),"ConditionalOperator",3,WORD)
    f.ref(cond,"oldcap")
    doubled,increment = binary(larger,"+",WORD)
    old,two = binary(doubled,"*",WORD)
    f.ref(old,"oldcap")
    literal(two,2,WORD)
    literal(increment,1,WORD)
    literal(first,15,WORD)
    rounded,divisor = binary(f.local(blocks,"count",CONST),"/",WORD)
    length,pad = binary(paren(rounded),"+",WORD)
    total = "("+f.ref(length,"cap")+" + "+literal(pad,BLOCK-1,WORD)+") / "+literal(divisor,BLOCK,WORD)
    size, = f.call(cast(f.local(allocate,"next",GEN),"BitCast",GEN),"malloc","void *")
    header,payload = binary(size,"+",wide)
    sizeof(header,"Generation")
    length,cell = binary(payload,"*",wide)
    f.ref(length,"count")
    sizeof(cell,CELL)
    test,miss = parts(check,"IfStmt",2)
    f.zero(test,"next")
    null(result(miss))

    dst,src = binary(count,"=",WORD)
    f.field(dst,"next","cap",False)
    f.ref(src,"cap")
    dst,src = binary(link,"=",GEN)
    f.field(dst,"next","older",False)
    null(src)
    dst,src = binary(stamp,"=",WORD)
    f.field(dst,"next","retired",False)
    literal(src,0,WORD)
    dst,src = binary(attach,"=",WORD)
    f.field(dst,"next","attached",False)
    literal(src,0,WORD)
    no_op(hook)
    f.ref(result(reply),"next")
    return total


def initialize(unit):
    f = Function(unit,"initialize","bool (Generation *, size_t)",[("next",GEN),("from",WORD)],4)
    attach,limit,loop,ok = f.body
    boundary,allocate = parts(attach,"IfStmt",2)
    offset,zero = binary(boundary,"==","int")
    address(f,offset,"from","%")
    literal(zero,0,WORD)
    left,count,part,check,install,advance,trace = parts(allocate,"CompoundStmt",7)
    cap,begin = binary(f.local(left,"left",CONST),"-",WORD)
    f.field(cap,"next","cap")
    f.ref(begin,"from")
    test,tail,full = parts(f.local(count,"count",CONST),"ConditionalOperator",3,WORD)
    length,bound = binary(test,"<","int")
    f.ref(length,"left")
    literal(bound,BLOCK,WORD)
    f.ref(tail,"left")
    cells = "min "+literal(full,BLOCK,WORD)+" (cap - start)"
    size, = f.call(cast(f.local(part,"part",CELL),"BitCast",CELL),"malloc","void *")
    amount,element = binary(size,"*","unsigned long")
    f.ref(amount,"count")
    sizeof(element,"Cell")
    missing,fail = parts(check,"IfStmt",2)
    f.zero(missing,"part")
    returned(fail,0)
    dst,src = binary(install,"=",CELL)
    address(f,f.segment(dst,"next"),"from","/")
    f.ref(src,"part")
    f.field(prefix(advance,"++",WORD),"next","attached",False)
    no_op(trace)

    # Reuse M16's loop recognizer only after checking every statement
    # surrounding the loop. The step is the default preprocessed value.
    f.body = [limit,loop]
    width,(k,v,hook) = inc.slice_loop(f,"next",INIT)
    for inst,field in ((k,"key"),(v,"value")):
        member,zero = f.op(inst,"init")
        f.slot(member,"next","i",field)
        literal(zero,0,WORD)
    no_op(hook)
    returned(ok,1)
    return width,cells


def begin(unit):
    f = Function(unit,"begin","Generation *(size_t)",[("oldcap",WORD)],3)
    alloc,rollback,reply = f.body
    cap, = f.call(f.local(alloc,"next",GEN),"reserve",GEN)
    f.ref(cap,"oldcap")
    test,cleanup = parts(rollback,"IfStmt",2)
    reserved,failed = binary(test,"&&","int")
    f.ref(reserved,"next")
    target,start = f.call(prefix(failed,"!","int"),"initialize","bool")
    f.ref(target,"next")
    literal(start,0,WORD)
    release,miss = parts(cleanup,"CompoundStmt",2)
    f.ref(f.free(release),"next")
    null(result(miss))
    f.ref(result(reply),"next")


def transfer(unit):
    f = Function(unit,"transfer","void (Generation *, Generation *, size_t)",
                 [("next",GEN),("old",GEN),("from",WORD)],2)
    width,(hook,read,branch) = inc.slice_loop(f,"old",COPY)
    no_op(hook)
    ptr, = f.op(f.local(read,"k",CONST),"load")
    f.slot(ptr,"old","i","key")
    cond,work = parts(branch,"IfStmt",2)
    f.ref(cond,"k")
    val,copy,trace = parts(work,"CompoundStmt",3)
    ptr, = f.op(f.local(val,"v",CONST),"load")
    f.slot(ptr,"old","i","value")
    dst,k,v = f.call(copy,"build_entry","void")
    f.ref(dst,"next")
    f.ref(k,"k")
    f.ref(v,"v")
    no_op(trace)
    return width


def bootstrap(f,node):
    miss,body = parts(node,"IfStmt",2)
    f.zero(miss,"g")
    alloc,fail,store,ok = parts(body,"CompoundStmt",4)
    arg, = f.call(f.local(alloc,"first",GEN),"begin",GEN)
    literal(arg,0,WORD)
    absent,denied = parts(fail,"IfStmt",2)
    f.zero(absent,"first")
    returned(denied,0)
    s,old,first,k,v = f.call(store,"publish","void")
    f.ref(s,"s")
    null(old)
    f.ref(first,"first")
    f.ref(k,"key")
    f.ref(v,"value")
    returned(ok,1)


def schedule(f,q,span,init_at,copy_at):
    rounded,divisor = binary(f.local(q,"q",CONST),"/",WORD)
    cap,one_ = binary(paren(rounded),"+",WORD)
    f.field(cap,"g","cap")
    unit = "(cap+"+literal(one_,1,WORD)+")/"+literal(divisor,8,WORD)
    rounded,divisor = binary(f.local(span,"span",CONST),"/",WORD)
    q_,pad = binary(paren(rounded),"+",WORD)
    length = "("+f.ref(q_,"q")+"+"+literal(pad,3,WORD)+")/"+literal(divisor,4,WORD)
    end,twice = binary(f.local(init_at,"init_at",CONST),"-",WORD)
    two,s = binary(twice,"*",WORD)
    start_init = inc.multiple(f,end,4)+" - "+literal(two,2,WORD)+"*"+f.ref(s,"span")+" q"
    end,s = binary(f.local(copy_at,"copy_at",CONST),"-",WORD)
    start_copy = inc.multiple(f,end,4)+" - "+f.ref(s,"span")+" q"
    return unit,length,start_init,start_copy


def cursor(f,node,phase):
    diff,stride = binary(node,"*",WORD)
    used,base = binary(paren(diff),"-",WORD)
    f.ref(base,phase)
    gate,width = {"init_at":("beginInit",INIT),"copy_at":("beginCopy",COPY)}[phase]
    return "("+f.ref(used,"used")+" - "+gate+" q)*"+literal(stride,width,WORD)


def compare(f,node,left,op,right):
    a,b = binary(node,op,"int")
    f.ref(a,left)
    f.ref(b,right)


def prepare(f,node):
    test,work = parts(node,"IfStmt",2)
    lower,upper = binary(test,"&&","int")
    distinct,started = binary(lower,"&&","int")
    f.ref(cast(distinct,"IntegralCast","int"),"fresh")
    compare(f,started,"used",">=","init_at")
    compare(f,upper,"used","<","copy_at")
    choose, = parts(work,"CompoundStmt",1)
    first,reserve,later = parts(choose,"IfStmt",3)
    compare(f,first,"used","==","init_at")
    assign,check = parts(reserve,"CompoundStmt",2)
    dst,call = binary(assign,"=",GEN)
    f.field(dst,"s","next",False)
    size, = f.call(call,"begin",GEN)
    f.field(size,"g","cap")
    missing,fail = parts(check,"IfStmt",2)
    f.field(prefix(missing,"!","int"),"s","next")
    returned(fail,0)
    failed,stop = parts(later,"IfStmt",2)
    dst,start = f.call(prefix(failed,"!","int"),"initialize","bool")
    f.field(dst,"s","next")
    returned(parts(stop,"CompoundStmt",1)[0],0)
    return cursor(f,start,"init_at")


def cutover(f,node):
    test,body = parts(node,"IfStmt",2)
    inc.threshold(f,test,4,"==",True)
    copy,store,reply = parts(body,"CompoundStmt",3)
    dst,src,start = f.call(copy,"transfer","void")
    f.field(dst,"s","next")
    f.ref(src,"g")
    final = cursor(f,start,"copy_at")
    s,old,target,k,v = f.call(store,"publish","void")
    f.ref(s,"s")
    f.ref(old,"g")
    f.field(target,"s","next")
    f.ref(k,"key")
    f.ref(v,"value")
    returned(reply,1)
    return final


def mirror(f,node):
    gate,work = parts(node,"IfStmt",2)
    compare(f,gate,"used",">=","copy_at")
    start,backfill,slice_ = parts(work,"CompoundStmt",3)
    pos = cursor(f,f.local(start,"from",CONST),"copy_at")
    changed,copy = parts(backfill,"IfStmt",2)
    compare(f,changed,"index","<","from")
    put,trace = parts(copy,"CompoundStmt",2)
    next_,k,v = f.call(put,"build_entry","void")
    f.field(next_,"s","next")
    f.ref(k,"key")
    f.ref(v,"value")
    no_op(trace)
    fresh,send = parts(slice_,"IfStmt",2)
    f.ref(fresh,"fresh")
    dst,src,begin = f.call(send,"transfer","void")
    f.field(dst,"s","next")
    f.ref(src,"g")
    f.ref(begin,"from")
    return pos


def put_locked(unit):
    f = Function(unit,"put_locked","bool (Shard *, size_t, size_t)",
                 [("s",SHARD),("key",WORD),("value",WORD)],16)
    (zero,read,first,q,span,init_at,copy_at,used,seek,slot,fresh,
     begin,finish,change,progress,ok) = f.body
    cond,fail = parts(zero,"IfStmt",2)
    f.zero(cond,"key")
    returned(fail,0)
    root, = f.op(f.local(read,"g",GEN),"load",root=True)
    f.field(root,"s","root",False)
    bootstrap(f,first)
    phases = schedule(f,q,span,init_at,copy_at)
    f.field(f.local(used,"used",CONST),"s","used")
    g,k = f.call(f.local(seek,"index",CONST),"seek",WORD)
    f.ref(g,"g")
    f.ref(k,"key")
    g,i = f.call(f.local(slot,"slot",CELL),"cell",CELL)
    f.ref(g,"g")
    f.ref(i,"index")
    check = cast(f.local(fresh,"fresh","const bool"),"IntegralToBoolean","bool")
    occupied,empty = binary(check,"==","int")
    key, = f.op(occupied,"load")
    inc.slot_field(f,key,"key")
    literal(empty,0,WORD)
    initial = prepare(f,begin)
    final = cutover(f,finish)
    inc.foreground(f,change)
    pos = mirror(f,progress)
    require(final==pos,"final transfer starts at a different cursor")
    returned(ok,1)
    return (*phases,initial,pos)


def translate(unit,prior):
    for name in INHERITED:
        require(unit.canonical(name)==prior.canonical(name),"changed M16 logic in "+name)
    for name in RELEASE:
        require(canonical_release(unit,name,True)==canonical_release(prior,name,False),
                "changed M16 disposal protocol in "+name)
    dispose(unit)
    block,offset = cell(unit)
    read_slot(unit)
    seek(unit)
    build_entry(unit)
    blocks = reserve(unit)
    init_width,cells = initialize(unit)
    begin(unit)
    copy_width = transfer(unit)
    q,span,init_at,copy_at,initial,pos = put_locked(unit)
    return f"""namespace Inc

-- Extracted from the typed writer, slice loops and segment address calculations.
-- Bounds are exclusive. 'used' counts committed keys before this put.
def unitSize (cap : Nat) := {q}
def span (q : Nat) := {span}
def beginInit (q : Nat) := {init_at}
def beginCopy (q : Nat) := {copy_at}
def initStart (q used : Nat) := {initial}
def copyStart (q used : Nat) := {pos}
def initEnd (q used cap : Nat) := min (initStart q used + {init_width}) cap
def copyEnd (q used cap : Nat) := min (copyStart q used + {copy_width}) cap
def mirror (index q used : Nat) : Prop := beginCopy q ≤ used ∧ index < copyStart q used
def block (i : Nat) := {block}
def offset (i : Nat) := {offset}
def blocks (cap : Nat) := {blocks}
def cells (cap start : Nat) := {cells}

end Inc
"""


def extract(root: Path) -> str:
    return translate(Unit(parse(root,"segmented_map.c")),
                     inc.Unit(parse(clv.ROOT,"incremental_map.c")))
