"""Extract the Clang 19 reader into a Lean function over sampled frames.

Only the reviewed, read-only profile of select_shard, cm_get and read_slot
is supported. A stubbed-out HOOK is admissible only as (void)0. The input
frame sequence represents SC loads from one retained generation. The
relation of those loads to the world history is a separate proof obligation.
"""
import json

import clv
import mutex
from clv import require


def parts(x, kind, count=None, typ=None):
    children=x.get("inner",[])
    require(x.get("kind")==kind and (count is None or len(children)==count) and
            (typ is None or ty(x)==typ),"unexpected "+kind+" shape or type in scalar read")
    return children


def ty(node):
    t=node.get("type",{})
    q=t.get("qualType")
    if q in ("size_t","const size_t"):
        require(t.get("desugaredQualType")==q.replace("size_t","unsigned long"),
                "expected unsigned long index")
    return q


def one(xs,why):
    require(len(xs)==1,why)
    return xs[0]


def cast(node,kind,t):
    require(node.get("castKind")==kind,"expected "+kind)
    return parts(node,"ImplicitCastExpr",1,t)[0]


def prefix(node,op,t):
    require(node.get("opcode")==op and node.get("isPostfix") is False,"expected prefix "+op)
    return parts(node,"UnaryOperator",1,t)[0]


def binary(node,op,t):
    require(node.get("opcode")==op,"expected "+op)
    return parts(node,"BinaryOperator",2,t)


def literal(node,value,t):
    if t!="int":
        node=cast(node,"IntegralCast" if t=="size_t" else "IntegralToBoolean",t)
    parts(node,"IntegerLiteral",0,"int")
    require(node.get("value")==str(value),"expected literal "+str(value))
    return str(value) if t!="bool" else ("true" if value else "false")


def returned(node,value):
    return literal(parts(node,"ReturnStmt",1)[0],value,"bool")


def no_op(node):
    inner=parts(node,"ParenExpr",1,"void")[0]
    require(inner.get("castKind")=="ToVoid","test hook present")
    literal(parts(inner,"CStyleCastExpr",1,"void")[0],0,"int")


def match_decl(node,decl):
    parts(node,"DeclRefExpr",0,ty(decl))
    ref=node["referencedDecl"]
    require(all(ref[k]==decl[k] for k in ("id","kind","name")) and ty(ref)==ty(decl),
            "declaration mismatch for "+decl["name"])


def describe(tree):
    nodes=parts(tree,"TranslationUnitDecl")
    decls={}
    for name in ["select_shard","read_slot","cm_get"]:
        decls[name]=one([n for n in nodes if n["kind"]=="FunctionDecl" and n["name"]==name
                          and any(k["kind"]=="CompoundStmt" for k in n.get("inner",[]))],
                         "need exactly one definition of "+name)
    mode=one([x for n in nodes if n["kind"]=="EnumDecl" and n.get("name")=="memory_order"
              for x in n["inner"] if x.get("name")=="memory_order_seq_cst"],"missing memory order")
    require(parts(mode,"EnumConstantDecl",1,"int")[0].get("value")=="5","SC enum changed")
    fields={}
    for record,shape in {
        "CMap":[("count","size_t"),("shards","Shard[]")],
        "Shard":[("root","_Atomic(Generation *)"),("lock","pthread_mutex_t"),("used","size_t")],
        "Generation":[("cap","size_t"),("older","Generation *"),("slots","Cell[]")],
        "Cell":[("key","_Atomic(size_t)"),("value","_Atomic(size_t)")]
    }.items():
        rows=one([n["inner"] for n in nodes if n["kind"]=="RecordDecl" and n.get("tagUsed")=="struct"
                  and n.get("completeDefinition") and
                  [(x.get("name"),x.get("type",{}).get("qualType")) for x in n["inner"]]==shape],
                 "unexpected "+record+" fields")
        for x in rows:
            require(x["kind"]=="FieldDecl" and not x.get("isBitfield"),"unsupported field")
            fields[record,x["name"]]=x
    return decls,mode,fields


class Function:
    """Bind operands by declaration identity, never by spelling alone."""
    def __init__(self,env,name,signature,params,rows):
        self.decls,self.mode,self.fields=env
        fn=self.decls[name]
        args=parts(fn,"FunctionDecl",len(params)+1,signature)
        require((name=="cm_get" and not fn.get("storageClass")) or
                (name!="cm_get" and fn.get("storageClass")=="static" and fn.get("inline")),
                "unexpected storage")
        self.names={}
        for x,(key,t) in zip(args[:-1],params,strict=True):
            parts(x,"ParmVarDecl",0,t)
            require(x.get("name")==key,"parameter mismatch")
            self.names[key]=x
        self.body=parts(args[-1],"CompoundStmt",rows)

    def local(self,stmt,name,t):
        var=parts(stmt,"DeclStmt",1)[0]
        require(var.get("init")=="c" and not var.get("storageClass") and var.get("name")==name
                and name not in self.names,"expected initialized local "+name)
        self.names[name]=var
        return parts(var,"VarDecl",1,t)[0]

    def ref(self,node,name,load=True):
        decl=self.names[name]
        if load:
            node=cast(node,"LValueToRValue",ty(decl).removeprefix("const "))
        match_decl(node,decl)
        return {"key":"k","g":"cap","seen":"seen","i":"i","cap":"cap"}.get(name,name)

    def member(self,node,record,field):
        decl=self.fields[record,field]
        require(node.get("isArrow")==(record!="Cell") and node.get("name")==field and
                node.get("referencedMemberDecl")==decl["id"],"wrong "+record+"."+field)
        return parts(node,"MemberExpr",1,ty(decl))[0]

    def index(self,node,record,field,element,base):
        arr,idx=parts(node,"ArraySubscriptExpr",2,element)
        array=cast(arr,"ArrayToPointerDecay",element+" *")
        self.ref(self.member(array,record,field),base)
        return idx

    def call(self,node,name,t):
        fn,*args=parts(node,"CallExpr",None,t)
        decl=self.decls[name]
        require(fn.get("castKind")=="FunctionToPointerDecay","expected direct call")
        match_decl(parts(fn,"ImplicitCastExpr",1)[0],decl)
        return args

    def atomic(self,node,field):
        t="Generation *" if field=="root" else "size_t"
        ptr,order=parts(node,"AtomicExpr",2,t)
        require(node.get("name")=="__c11_atomic_load","expected an atomic load")
        match_decl(order,self.mode)
        elem=prefix(ptr,"&","_Atomic("+t+") *")
        if field=="root":
            self.ref(self.member(elem,"Shard","root"),"s")
            return
        cell=self.member(elem,"Cell",field)
        idx=self.ref(self.index(cell,"Generation","slots","Cell","g"),"i")
        time,field_name={"key":("d","f_keys"),"value":("(d+1)","f_values")}[field]
        return f"(f {time}).{field_name}.buf.data {idx}"

    def zero(self,node,name):
        return self.ref(prefix(node,"!","int"),name)+" = 0"


def routing(env):
    fn=Function(env,"select_shard","Shard *(CMap *, size_t)",[("map","CMap *"),("key","size_t")],1)
    address=parts(fn.body[0],"ReturnStmt",1)[0]
    index=fn.index(prefix(address,"&","Shard *"),"CMap","shards","Shard","map")
    key,mask=binary(index,"&","size_t")
    count,one_word=binary(parts(mask,"ParenExpr",1,"size_t")[0],"-","size_t")
    fn.ref(fn.member(cast(count,"LValueToRValue","size_t"),"CMap","count"),"map")
    return fn.ref(key,"key")+" &&& (n-"+literal(one_word,1,"size_t")+")"


def wrapper(env):
    fn=Function(env,"cm_get","bool (CMap *, size_t, size_t *)",
                [("map","CMap *"),("key","size_t"),("out","size_t *")],6)
    early,s,g,hook,hit,ret=fn.body
    cond,miss=parts(early,"IfStmt",2)
    m,k=fn.call(fn.local(s,"s","Shard *"),"select_shard","Shard *")
    fn.ref(m,"map")
    fn.ref(k,"key")
    fn.atomic(fn.local(g,"g","Generation *"),"root")
    no_op(hook)
    root,key,out,trace=fn.call(fn.local(hit,"hit","const bool"),"read_slot","bool")
    fn.ref(root,"g")
    fn.ref(key,"key")
    fn.ref(out,"out")
    literal(trace,1,"bool")
    fn.ref(parts(ret,"ReturnStmt",1)[0],"hit")
    return fn.zero(cond,"key"),returned(miss,0)


def reader(env):
    fn=Function(env,"read_slot","bool (Generation *, size_t, size_t *, bool)",
                [("g","Generation *"),("key","size_t"),("out","size_t *"),("trace","bool")],5)
    guard,cursor,start,loop,exhausted=fn.body
    cond,early=parts(guard,"IfStmt",2)
    null,zero=binary(cond,"||","int")
    skip=fn.zero(null,"g")+" ∨ "+fn.zero(zero,"key")
    width=fn.local(cursor,"cap","const size_t")
    fn.ref(fn.member(cast(width,"LValueToRValue","size_t"),"Generation","cap"),"g")
    k,n=binary(fn.local(start,"i","size_t"),"%","size_t")
    initial=fn.ref(k,"key")+" % "+fn.ref(n,"cap")

    init,placeholder,test,step,body=parts(loop,"ForStmt",5)
    require(placeholder=={},"unexpected loop declaration")
    fuel=fn.ref(fn.local(init,"left","size_t"),"cap")
    left,bound=binary(test,"!=","int")
    fn.ref(left,"left")
    literal(bound,0,"size_t")
    fn.ref(prefix(step,"--","size_t"),"left",False)

    key_load,absent,found,advance=parts(body,"CompoundStmt",4)
    sample=fn.atomic(fn.local(key_load,"seen","const size_t"),"key")
    vacant,miss=parts(absent,"IfStmt",2)
    empty=fn.zero(vacant,"seen")
    cmp,hit=parts(found,"IfStmt",2)
    seen,key=binary(cmp,"==","int")
    same=fn.ref(seen,"seen")+" = "+fn.ref(key,"key")
    hook,set_out,success=parts(hit,"CompoundStmt",3)
    trace,ignored=parts(hook,"IfStmt",2)
    fn.ref(trace,"trace")
    no_op(ignored)
    dst,load=binary(set_out,"=","size_t")
    fn.ref(prefix(dst,"*","size_t"),"out")
    value=fn.atomic(load,"value")

    wrap,reset=parts(advance,"IfStmt",2)
    inc,limit=binary(wrap,"==","int")
    next_i=fn.ref(prefix(inc,"++","size_t"),"i",False)+"+1"
    lhs,rhs=binary(reset,"=","size_t")
    fn.ref(lhs,"i",False)
    new_i=f'if {next_i} = {fn.ref(limit,"cap")} then {literal(rhs,0,"size_t")} else {next_i}'

    test,short=wrapper(env)
    return f"""namespace LF
open CM Project CL

-- Extracted from select_shard, cm_get and read_slot. The caller supplies
-- the frames of the generation captured by the one SC root load. A null
-- root is represented by capacity zero. A hit samples a later value frame.
def extractedRoute (n k : Nat) : Nat := {routing(env)}

theorem extracted_route (n k : Nat) (valid : WidthOK n) :
    extractedRoute n k = k % n := Batch.mask_eq_mod valid k

-- A distinct exhaustion marker lets us prove the defensive return unreachable.
def extractedLoop (f : Nat → Obj) (cap k fallback : Nat) :
    Nat → Nat → Nat → Option (Nat × Reply)
  | 0, _, _ => none
  | left+1, d, i =>
    let seen := {sample}
    if {empty} then some (d,.get {returned(miss,0)} fallback)
    else if {same} then some (d+1,.get {returned(success,1)} ({value}))
    else extractedLoop f cap k fallback left (d+1) ({new_i})

def extracted (f : Nat → Obj) (cap k fallback : Nat) : Option (Nat × Reply) :=
  if {test} then some (0,.get {short} fallback)
  else if {skip} then some (0,.get {returned(early,0)} fallback)
  else extractedLoop f cap k fallback {fuel} 0 ({initial})

def extractedReply (f : Nat → Obj) (cap k fallback : Nat) : Reply :=
  match extracted f cap k fallback with
  | some (_,r) => r
  | none => .get {returned(exhausted,0)} fallback

private theorem extracted_loop_eq (f : Nat → Obj) (cap k fallback left d i : Nat) :
    extractedLoop f cap k fallback left d i = probeLoop f cap k fallback left d i := by
  induction left generalizing d i with
  | zero => rfl
  | succ _ ih => simp only [extractedLoop,probeLoop,ih]

theorem extracted_eq (f : Nat → Obj) (cap k fallback : Nat) :
    extracted f cap k fallback = probe f cap k fallback := by
  by_cases zero : k = 0 <;> simp [extracted,probe,zero,extracted_loop_eq]

theorem extracted_total {{f : Nat → Obj}} {{cap : Nat}} (h : Frames f cap) (k fallback : Nat) :
    ∃ t r, extracted f cap k fallback = some (t,r) ∧ t ≤ cap ∧
    Spec (view (f t)) (.get k fallback) r (view (f t)) := by
  rw [extracted_eq]
  exact probe_total h k fallback

theorem extracted_reply {{f : Nat → Obj}} {{cap : Nat}} (h : Frames f cap) (k fallback : Nat) :
    ∃ t ≤ cap, Spec (view (f t)) (.get k fallback) (extractedReply f cap k fallback) (view (f t)) := by
  obtain ⟨t,r,run,le,post⟩ := extracted_total h k fallback
  exact ⟨t,le,by simpa [extractedReply,run] using post⟩

end LF
"""


def emit(path):
    raw=clv.run([clv.frontend.CLANG,*mutex.CC,"-Xclang","-ast-dump=json","-fsyntax-only",
                 "runtime/atomic_map.c"],path)
    return reader(describe(json.loads(raw))).encode()
