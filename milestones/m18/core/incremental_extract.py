"""M16's rejecting Clang profile. Only the reviewed writer protocol is admitted.

Compare untouched functions with M15 modulo Clang declaration IDs and source
positions. Check the new statements by type, binding, operator, operand order
and control flow. Translate schedule arithmetic into Lean over naturals.
Arithmetic safety is a separate proof, as are the loop coverage properties.
"""
from pathlib import Path
import clv
from clv import require
from core import atomic_extract as ast
from core import epoch_extract as epoch
from core.atomic_extract import parts, ty, one, prefix, binary, cast, literal, no_op, match_decl
from core.epoch_extract import parse, definition, GEN, MAP, ATOM, SHARD, WORD, value, result

CELL = "Cell *"
CONST = "const size_t"
GEN_ATOM = "_Atomic(Generation *)"
RELAXED = "memory_order_relaxed"
SC = "memory_order_seq_cst"
INHERITED = [k for k in epoch.INHERITED + epoch.NEW if k not in ("grow","put_locked")]
NEW = "reserve initialize transfer publish put_locked".split()


class Unit(epoch.Unit):
    """Check M16's records by declaration, including the private shard pointer."""
    def __init__(self,tree):
        nodes = parts(tree,"TranslationUnitDecl")
        self.decls = {k:definition(nodes,k) for k in INHERITED + NEW}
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
            "Generation":[("cap",WORD),("older",GEN),("retired",WORD),("slots","Cell[]")]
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


class Function(epoch.Function):
    def __init__(self,u,name,signature,params,count):
        self.decls,self.fields,self.mode = u.decls,u.fields,u.sc
        self.names = {}
        fn = self.decls[name]
        args = parts(fn,"FunctionDecl",len(params)+1,signature)
        require(fn.get("storageClass")==(None if name.startswith("cm_") else "static"),
                "unexpected linkage for "+name)
        for x,(key,t) in zip(args[:-1],params,strict=True):
            parts(x,"ParmVarDecl",0,t)
            require(x["name"]==key,"wrong parameter in "+name)
            self.names[key] = x
        self.body = parts(args[-1],"CompoundStmt",count)

    def field(self,node,base,field,load=True):
        rec = ty(self.names[base]).removesuffix(" *")
        if load:
            node = value(node,ty(self.fields[rec,field]))
        self.ref(self.member(node,rec,field),base)

    def op(self,node,kind,order=RELAXED,root=False):
        pointer,t = (GEN_ATOM,GEN) if root else (ATOM,WORD)
        arity = 2 if kind in ("init","load") else 3
        addr,*rest = parts(node,"AtomicExpr",arity,t if kind in ("load","fetch_add") else "void")
        require(node.get("name")=="__c11_atomic_"+kind,"expected atomic "+kind)
        if kind!="init":
            match_decl(rest.pop(0),self.decls[order])
        return (prefix(addr,"&",pointer+" *"),*rest)

    def slot(self,node,base,idx,field):
        cell = self.member(node,"Cell",field)
        self.ref(self.index(cell,"Generation","slots","Cell",base),idx)


def null(node):
    paren = cast(node,"NullToPointer",GEN)
    n = parts(paren,"ParenExpr",1,"void *")[0]
    require(n.get("castKind")=="NullToPointer","expected null")
    literal(parts(n,"CStyleCastExpr",1,"void *")[0],0,"int")


def sizeof(node,record):
    parts(node,"UnaryExprOrTypeTraitExpr",0,"unsigned long")
    require(node.get("name")=="sizeof" and node.get("argType",{}).get("qualType")==record,
            "wrong allocation element "+record)


def paren(node,t=WORD):
    return parts(node,"ParenExpr",1,t)[0]


def lifetime(unit):
    # Inspect the additional private initialization and disposal, then
    # compare *all* remaining statements to their checked M15 counterparts.
    f = Function(unit,"cm_create","CMap *(size_t)",[("shards",WORD)],8)
    body = parts(parts(f.body[6],"ForStmt",5)[4],"CompoundStmt",6)
    f.local(body[0],"s",SHARD)
    dst,src = binary(body[3],"=",GEN)
    f.field(dst,"s","next",False)
    null(src)
    del body[3]

    f = Function(unit,"cm_destroy","void (CMap *)",[("map",MAP)],3)
    body = parts(parts(f.body[1],"ForStmt",5)[4],"CompoundStmt",4)
    f.local(body[0],"s",SHARD)
    test,release = parts(body[1],"IfStmt",2)
    f.field(test,"s","next")
    arg, = f.call(release,"free","void")
    f.field(cast(arg,"BitCast","void *"),"s","next")
    del body[1]


def reserve(unit):
    f = Function(unit,"reserve","Generation *(size_t)",[("oldcap",WORD)],10)
    limit,early,capacity,allocate,check,count,link,stamp,hook,reply = f.body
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
    size, = f.call(cast(f.local(allocate,"next",GEN),"BitCast",GEN),"malloc","void *")
    header,payload = binary(size,"+",wide)
    sizeof(header,"Generation")
    length,cell = binary(payload,"*",wide)
    f.ref(length,"cap")
    sizeof(cell,"Cell")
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
    no_op(hook)
    f.ref(result(reply),"next")


def slice_loop(f,base,budget):
    # Conditional operator is exactly min(from + budget, base->cap).
    limit,loop = f.body
    cmp,upto,other = parts(f.local(limit,"end",CONST),"ConditionalOperator",3,WORD)
    advance,maxcap = binary(cmp,"<","int")
    for x,cap in ((advance,maxcap),(upto,other)):
        a,b = binary(x,"+",WORD)
        f.ref(a,"from")
        width = literal(b,budget,WORD)
        f.field(cap,base,"cap")
    start,hole,test,inc,body = parts(loop,"ForStmt",5)
    require(hole=={},"unexpected loop declaration")
    f.ref(f.local(start,"i",WORD),"from")
    i,end = binary(test,"<","int")
    f.ref(i,"i")
    f.ref(end,"end")
    f.ref(prefix(inc,"++",WORD),"i",False)
    return width,parts(body,"CompoundStmt",3)


def initialize(unit):
    f = Function(unit,"initialize","void (Generation *, size_t)",[("next",GEN),("from",WORD)],2)
    width,(k,v,hook) = slice_loop(f,"next",16)
    for inst,field in ((k,"key"),(v,"value")):
        member,zero = f.op(inst,"init")
        f.slot(member,"next","i",field)
        literal(zero,0,WORD)
    no_op(hook)
    return width


def transfer(unit):
    f = Function(unit,"transfer","void (Generation *, Generation *, size_t)",
                 [("next",GEN),("old",GEN),("from",WORD)],2)
    width,(hook,read,branch) = slice_loop(f,"old",8)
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


def publish(unit):
    f = Function(unit,"publish","void (Shard *, Generation *, Generation *, size_t, size_t)",
                 [("s",SHARD),("old",GEN),("next",GEN),("key",WORD),("value",WORD)],8)
    put,link,clear,before,store,after,bump,increase = f.body
    dst,k,v = f.call(put,"build_entry","void")
    f.ref(dst,"next")
    f.ref(k,"key")
    f.ref(v,"value")
    dst,src = binary(link,"=",GEN)
    f.field(dst,"next","older",False)
    f.ref(src,"old")
    dst,src = binary(clear,"=",GEN)
    f.field(dst,"s","next",False)
    null(src)
    no_op(before)
    root,ptr = f.op(store,"store",SC,root=True)
    f.field(root,"s","root",False)
    f.ref(ptr,"next")
    no_op(after)
    test,body = parts(bump,"IfStmt",2)
    f.ref(test,"old")
    tag,trace = parts(body,"CompoundStmt",2)
    field,tick = binary(tag,"=",WORD)
    f.field(field,"old","retired",False)
    owner,one_ = f.op(tick,"fetch_add",SC)
    f.field(value(f.member(owner,"CMap","clock"),MAP),"s","owner",False)
    literal(one_,1,WORD)
    no_op(trace)
    f.field(prefix(increase,"++",WORD),"s","used",False)


def slot_field(f,node,field):
    # Here the receiver is slot->..., unlike old->slots[i].field above.
    base, = parts(node,"MemberExpr",1,ATOM)
    require(node.get("isArrow") is True and
            node.get("referencedMemberDecl")==f.fields["Cell",field]["id"],"wrong slot field")
    f.ref(base,"slot")


def bootstrap(f,node):
    miss,body = parts(node,"IfStmt",2)
    f.zero(miss,"g")
    alloc,fail,init,store,ok = parts(body,"CompoundStmt",5)
    arg, = f.call(f.local(alloc,"first",GEN),"reserve",GEN)
    literal(arg,0,WORD)
    absent,denied = parts(fail,"IfStmt",2)
    f.zero(absent,"first")
    ast.returned(denied,0)
    target,start = f.call(init,"initialize","void")
    f.ref(target,"first")
    literal(start,0,WORD)
    s,old,first,k,v = f.call(store,"publish","void")
    f.ref(s,"s")
    null(old)
    f.ref(first,"first")
    f.ref(k,"key")
    f.ref(v,"value")
    ast.returned(ok,1)


def multiple(f,node,multiplier):
    factor,q = binary(node,"*",WORD)
    return literal(factor,multiplier,WORD)+"*"+f.ref(q,"q")


def threshold(f,node,number,test,distinct):
    if distinct:
        fresh,node = binary(node,"&&","int")
        f.ref(cast(fresh,"IntegralCast","int"),"fresh")
    used,bound = binary(node,test,"int")
    f.ref(used,"used")
    if number==4:
        bound,last = binary(bound,"-",WORD)
        literal(last,1,WORD)
    return multiple(f,bound,number)


def cursor(f,node,phase,width):
    diff,inc = binary(node,"*",WORD)
    n,base = binary(paren(diff),"-",WORD)
    return "("+f.ref(n,"used")+"-"+multiple(f,base,phase)+")*"+literal(inc,width,WORD)


def allocation(f,node):
    test,body = parts(node,"IfStmt",2)
    threshold(f,test,2,"==",True)
    assign,check = parts(body,"CompoundStmt",2)
    dst,call = binary(assign,"=",GEN)
    f.field(dst,"s","next",False)
    size, = f.call(call,"reserve",GEN)
    f.field(size,"g","cap")
    missing,fail = parts(check,"IfStmt",2)
    f.field(prefix(missing,"!","int"),"s","next")
    ast.returned(fail,0)


def cutover(f,node):
    test,body = parts(node,"IfStmt",2)
    threshold(f,test,4,"==",True)
    copy,store,reply = parts(body,"CompoundStmt",3)
    dst,src,begin = f.call(copy,"transfer","void")
    f.field(dst,"s","next")
    f.ref(src,"g")
    final = cursor(f,begin,3,8)
    s,old,target,k,v = f.call(store,"publish","void")
    f.ref(s,"s")
    f.ref(old,"g")
    f.field(target,"s","next")
    f.ref(k,"key")
    f.ref(v,"value")
    ast.returned(reply,1)
    return final


def foreground(f,node):
    condition,insert,update = parts(node,"IfStmt",3)
    f.ref(condition,"fresh")
    data,hook,key,advance = parts(insert,"CompoundStmt",4)
    overwrite, = parts(update,"CompoundStmt",1)
    for stmt,field,order in [(data,"value",RELAXED),(key,"key",SC),(overwrite,"value",SC)]:
        dest,src = f.op(stmt,"store",order)
        slot_field(f,dest,field)
        f.ref(src,field)
    no_op(hook)
    f.field(prefix(advance,"++",WORD),"s","used",False)


def phases(f,node):
    test,work,earlier = parts(node,"IfStmt",3)
    gate = threshold(f,test,3,">=",False)
    start,backfill,slice_ = parts(work,"CompoundStmt",3)
    pos = cursor(f,f.local(start,"from",CONST),3,8)
    changed,copy = parts(backfill,"IfStmt",2)
    index,stop = binary(changed,"<","int")
    f.ref(stop,"from")
    diff, = parts(index,"CStyleCastExpr",1,WORD)
    require(index.get("castKind")=="IntegralCast","expected a slot displacement")
    ptr,base = binary(paren(diff,"long"),"-","long")
    f.ref(ptr,"slot")
    f.field(cast(base,"ArrayToPointerDecay",CELL),"g","slots",False)
    mirror,trace = parts(copy,"CompoundStmt",2)
    next_,k,v = f.call(mirror,"build_entry","void")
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

    first,init = parts(earlier,"IfStmt",2)
    threshold(f,first,2,">=",True)
    clear, = parts(init,"CompoundStmt",1)
    dst,begin = f.call(clear,"initialize","void")
    f.field(dst,"s","next")
    initial = cursor(f,begin,2,16)
    return initial,pos,gate


def put_locked(unit):
    f = Function(unit,"put_locked","bool (Shard *, size_t, size_t)",
                 [("s",SHARD),("key",WORD),("value",WORD)],12)
    zero,read,first,q,used,seek,fresh,begin,finish,change,help_,ok = f.body
    cond,fail = parts(zero,"IfStmt",2)
    f.zero(cond,"key")
    ast.returned(fail,0)
    root, = f.op(f.local(read,"g",GEN),"load",root=True)
    f.field(root,"s","root",False)
    bootstrap(f,first)
    rounded,divisor = binary(f.local(q,"q",CONST),"/",WORD)
    cap,one_ = binary(paren(rounded),"+",WORD)
    f.field(cap,"g","cap")
    unit_size = "(cap+"+literal(one_,1,WORD)+")/"+literal(divisor,8,WORD)
    f.field(f.local(used,"used",CONST),"s","used")
    g,k = f.call(f.local(seek,"slot",CELL),"seek",CELL)
    f.ref(g,"g")
    f.ref(k,"key")
    check = cast(f.local(fresh,"fresh","const bool"),"IntegralToBoolean","bool")
    occupied,empty = binary(check,"==","int")
    slot, = f.op(occupied,"load")
    slot_field(f,slot,"key")
    literal(empty,0,WORD)
    allocation(f,begin)
    last = cutover(f,finish)
    foreground(f,change)
    initial,pos,gate = phases(f,help_)
    require(last==pos,"final interval starts at a different cursor")
    ast.returned(ok,1)
    return unit_size,initial,pos,gate


def translate(unit,prior):
    lifetime(unit)
    for name in INHERITED:
        require(unit.canonical(name)==prior.canonical(name),"changed M15 logic in "+name)
    reserve(unit)
    init_width = initialize(unit)
    copy_width = transfer(unit)
    publish(unit)
    q,initial,pos,gate = put_locked(unit)
    return f"""namespace Inc

-- Extracted from the typed private-build loops and the mirrored-write
-- test. Bounds are exclusive. 'used' counts committed keys before this put.
def unitSize (cap : Nat) := {q}
def initStart (q used : Nat) := {initial}
def copyStart (q used : Nat) := {pos}
def initEnd (q used cap : Nat) := min (initStart q used + {init_width}) cap
def copyEnd (q used cap : Nat) := min (copyStart q used + {copy_width}) cap
def mirror (index q used : Nat) : Prop := {gate} ≤ used ∧ index < copyStart q used

end Inc
"""


def extract(root: Path) -> str:
    return translate(Unit(parse(root,"incremental_map.c")),
                     epoch.Unit(parse(clv.ROOT,"epoch_map.c"),True))
