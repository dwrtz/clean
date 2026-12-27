"""Check the three M18 builds separately and emit one family of Lean schedules.

Only put_locked, initialize and transfer differ from the M16 protocol. Bind
all remaining typed trees to the reviewed M16 definitions. Clang expands the
profile macros before this pass. Check both factors at every step-width site,
both copies of each ceil divisor and every use of either cursor.
"""
import json
from pathlib import Path

import clv, mutex
from clv import require
from core import incremental_extract as inc
from core.atomic_extract import parts, binary, cast, literal, prefix, returned, no_op
from core.incremental_extract import Function, CONST, CELL, GEN, SHARD, WORD, paren

FLAGS = [[], ["-DCM_PROFILE=1"], ["-DCM_PROFILE=2"]]
MODES = ("standard", "fast", "smooth")
DIVISORS = ((4,2), (4,4), (2,2))
NEW = ["initialize","transfer","put_locked"]
INHERITED = [k for k in inc.INHERITED + inc.NEW if k not in NEW]


def parse(root,profile):
    cmd = [clv.frontend.CLANG,*mutex.CC,*FLAGS[profile],"-Xclang","-ast-dump=json",
           "-fsyntax-only","runtime/delayed_map.c"]
    return inc.Unit(json.loads(clv.run(cmd,root)))


def step(node,base,div):
    # Both factors are C int literals, followed by one unsigned conversion.
    a,b = binary(paren(cast(node,"IntegralCast",WORD),"int"),"*","int")
    return literal(a,base,"int"),literal(b,div,"int")


def loop(f,base,scale,div):
    limit,body = f.body
    test,upto,other = parts(f.local(limit,"end",CONST),"ConditionalOperator",3,WORD)
    advance,cap = binary(test,"<","int")
    for x,end in ((advance,cap),(upto,other)):
        start,width = binary(x,"+",WORD)
        f.ref(start,"from")
        factors = step(width,scale,div)
        f.field(end,base,"cap")
    start,hole,test,inc_,work = parts(body,"ForStmt",5)
    require(hole=={},"unexpected loop condition declaration")
    f.ref(f.local(start,"i",WORD),"from")
    i,end = binary(test,"<","int")
    f.ref(i,"i")
    f.ref(end,"end")
    f.ref(prefix(inc_,"++",WORD),"i",False)
    return factors,parts(work,"CompoundStmt",3)


def initialize(unit,div):
    f = Function(unit,"initialize","void (Generation *, size_t)",[("next",GEN),("from",WORD)],2)
    factors,(k,v,hook) = loop(f,"next",16,div)
    for inst,field in ((k,"key"),(v,"value")):
        member,zero = f.op(inst,"init")
        f.slot(member,"next","i",field)
        literal(zero,0,WORD)
    no_op(hook)
    return factors


def transfer(unit,div):
    f = Function(unit,"transfer","void (Generation *, Generation *, size_t)",
                 [("next",GEN),("old",GEN),("from",WORD)],2)
    factors,(hook,read,branch) = loop(f,"old",8,div)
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
    return factors


def steps(f,node,name,div):
    top,denom = binary(f.local(node,name,CONST),"/",WORD)
    rounded,one = binary(paren(top),"-",WORD)
    q,delta = binary(rounded,"+",WORD)
    f.ref(q,"q")
    literal(delta,div,WORD)
    literal(one,1,WORD)
    return literal(denom,div,WORD)


def threshold(f,test,op,bound,fresh=True):
    if fresh:
        gate,test = binary(test,"&&","int")
        f.ref(cast(gate,"IntegralCast","int"),"fresh")
    used,at = binary(test,op,"int")
    f.ref(used,"used")
    f.ref(at,bound)


def cursor(f,node,bound,scale,div):
    diff,width = binary(node,"*",WORD)
    used,at = binary(paren(diff),"-",WORD)
    f.ref(used,"used")
    f.ref(at,bound)
    step(width,scale,div)


def allocation(f,node):
    test,body = parts(node,"IfStmt",2)
    threshold(f,test,"==","init_at")
    assign,check = parts(body,"CompoundStmt",2)
    dst,call = binary(assign,"=",GEN)
    f.field(dst,"s","next",False)
    size, = f.call(call,"reserve",GEN)
    f.field(size,"g","cap")
    missing,fail = parts(check,"IfStmt",2)
    f.field(prefix(missing,"!","int"),"s","next")
    returned(fail,0)


def cutover(f,node,div):
    test,body = parts(node,"IfStmt",2)
    inc.threshold(f,test,4,"==",True)
    copy,store,reply = parts(body,"CompoundStmt",3)
    dst,src,begin = f.call(copy,"transfer","void")
    f.field(dst,"s","next")
    f.ref(src,"g")
    cursor(f,begin,"copy_at",8,div)
    s,old,target,k,v = f.call(store,"publish","void")
    f.ref(s,"s")
    f.ref(old,"g")
    f.field(target,"s","next")
    f.ref(k,"key")
    f.ref(v,"value")
    returned(reply,1)


def phases(f,node,init_div,copy_div):
    test,work,earlier = parts(node,"IfStmt",3)
    threshold(f,test,">=","copy_at",False)
    start,backfill,slice_ = parts(work,"CompoundStmt",3)
    cursor(f,f.local(start,"from",CONST),"copy_at",8,copy_div)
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
    threshold(f,first,">=","init_at")
    clear, = parts(init,"CompoundStmt",1)
    dst,begin = f.call(clear,"initialize","void")
    f.field(dst,"s","next")
    cursor(f,begin,"init_at",16,init_div)


def translate(unit,prior,profile):
    for name in INHERITED:
        require(unit.canonical(name)==prior.canonical(name),"changed M16 logic in "+name)
    init_div,copy_div = DIVISORS[profile]
    base_i,di = initialize(unit,init_div)
    base_c,dc = transfer(unit,copy_div)
    f = Function(unit,"put_locked","bool (Shard *, size_t, size_t)",
                 [("s",SHARD),("key",WORD),("value",WORD)],16)
    zero,read,first,q,copy_n,init_n,copy_at,init_at,used,seek,fresh,begin,finish,change,help_,ok = f.body
    cond,fail = parts(zero,"IfStmt",2)
    f.zero(cond,"key")
    returned(fail,0)
    root, = f.op(f.local(read,"g",GEN),"load",root=True)
    f.field(root,"s","root",False)
    inc.bootstrap(f,first)
    rounded,divisor = binary(f.local(q,"q",CONST),"/",WORD)
    cap,one = binary(paren(rounded),"+",WORD)
    f.field(cap,"g","cap")
    unit_size = "(cap+"+literal(one,1,WORD)+")/"+literal(divisor,8,WORD)
    require(steps(f,copy_n,"copy_steps",copy_div)==dc,"copy divisor mismatch")
    require(steps(f,init_n,"init_steps",init_div)==di,"init divisor mismatch")
    deadline,n = binary(f.local(copy_at,"copy_at",CONST),"-",WORD)
    finish_count = inc.multiple(f,deadline,4)
    f.ref(n,"copy_steps")
    end,n = binary(f.local(init_at,"init_at",CONST),"-",WORD)
    f.ref(end,"copy_at")
    f.ref(n,"init_steps")
    f.field(f.local(used,"used",CONST),"s","used")
    g,k = f.call(f.local(seek,"slot",CELL),"seek",CELL)
    f.ref(g,"g")
    f.ref(k,"key")
    check = cast(f.local(fresh,"fresh","const bool"),"IntegralToBoolean","bool")
    occupied,empty = binary(check,"==","int")
    slot, = f.op(occupied,"load")
    inc.slot_field(f,slot,"key")
    literal(empty,0,WORD)
    allocation(f,begin)
    cutover(f,finish,copy_div)
    inc.foreground(f,change)
    phases(f,help_,init_div,copy_div)
    returned(ok,1)
    return unit_size,base_i,base_c,finish_count,di,dc


def extract(root: Path) -> str:
    prior = inc.Unit(inc.parse(clv.ROOT,"incremental_map.c"))
    rows = [translate(parse(root,i),prior,i) for i in range(len(FLAGS))]
    shared = {row[:4] for row in rows}
    require(len(shared)==1,"profiles disagree on common expressions")
    (q,init_base,copy_base,finish), = shared
    def cases(k):
        return "\n".join(f"  | .{mode} => {row[k]}" for mode,row in zip(MODES,rows,strict=True))
    return f"""namespace Inc

-- The cases are CM_PROFILE 0, 1 and 2 in that order.
inductive Mode where
  | standard | fast | smooth
  deriving DecidableEq, Repr

def unitSize (cap : Nat) := {q}
def initDiv : Mode → Nat
{cases(4)}
def copyDiv : Mode → Nat
{cases(5)}

def initStep (cfg : Mode) := {init_base} * initDiv cfg
def copyStep (cfg : Mode) := {copy_base} * copyDiv cfg
def initSteps (cfg : Mode) (q : Nat) := (q + initDiv cfg - 1) / initDiv cfg
def copySteps (cfg : Mode) (q : Nat) := (q + copyDiv cfg - 1) / copyDiv cfg
def beginCopy (cfg : Mode) (q : Nat) := {finish} - copySteps cfg q
def beginInit (cfg : Mode) (q : Nat) := beginCopy cfg q - initSteps cfg q
def initStart (cfg : Mode) (q used : Nat) := (used - beginInit cfg q) * initStep cfg
def copyStart (cfg : Mode) (q used : Nat) := (used - beginCopy cfg q) * copyStep cfg
def initEnd (cfg : Mode) (q used cap : Nat) := min (initStart cfg q used + initStep cfg) cap
def copyEnd (cfg : Mode) (q used cap : Nat) := min (copyStart cfg q used + copyStep cfg) cap
def mirror (cfg : Mode) (index q used : Nat) : Prop :=
  beginCopy cfg q ≤ used ∧ index < copyStart cfg q used

end Inc
"""
