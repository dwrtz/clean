"""Clang 19 to Lean translation of the value-only dispatch decision.

This extension admits a narrow, pinned C17 function. It translates scalar
comparisons, pure conditional expressions, unsigned subtraction, const
locals, early returns and three-field compound literals. No pointer access
or calls are admitted here. Names bind to Clang declaration identities.
"""
import json
import clv, mutex
from clv import require

TAGS = ("invalid","idle","wait","full","age","drain")
WORD = {"size_t","uint64_t","const uint64_t","unsigned long"}
PARAM = ["p","ready","oldest","now","drain"]
LOCAL = ["room","limit","elapsed"]


def children(node):
    return node.get("inner",[])


def typ(n):
    return n.get("type",{}).get("qualType")


def single(n,kind):
    require(n["kind"]==kind and len(children(n))==1,"expected "+kind)
    return children(n)[0]


def translate(tree):
    nodes = children(tree)
    enums = {x["name"]:x for n in nodes if n["kind"]=="EnumDecl" for x in children(n)}
    bound = single(enums["CM_BATCH_MAX"],"EnumConstantDecl")
    require(bound["kind"]=="ConstantExpr" and bound["value"]=="64","unexpected batch bound")
    order = ["CM_"+k.upper() for k in TAGS]
    require(any([x.get("name") for x in children(n)]==order for n in nodes if n["kind"]=="EnumDecl")
            and all(not children(enums[k]) for k in order),"unexpected trigger encoding")
    root, = [n for n in nodes if n["kind"]=="FunctionDecl" and n["name"]=="decide"]
    require(root["storageClass"]=="static" and root["inline"] and
            typ(root)=="CMDecision (CMPolicy, size_t, uint64_t, uint64_t, _Bool)","unexpected ABI")
    args, body = children(root)[:-1],children(root)[-1]
    require([x.get("name") for x in args]==PARAM and
            all(x["kind"]=="ParmVarDecl" for x in args) and body["kind"]=="CompoundStmt","parameters")
    names = {x["id"]:x["name"] for x in args}
    for n in nodes:
        if n["kind"]=="TypedefDecl" and n["name"] in {"size_t","uint64_t"}:
            require(n["type"].get("desugaredQualType",typ(n))=="unsigned long","unsigned width")

    def expr(n,sort):
        k = n["kind"]
        sub = children(n)
        t = typ(n)
        if k=="ImplicitCastExpr":
            child = single(n,k)
            if n["castKind"]=="IntegralCast":
                require(((sort=="word" and t in WORD) or (sort=="tag" and t=="CMTrigger"))
                        and typ(child)=="int" and child["kind"] in {"IntegerLiteral","DeclRefExpr"},
                        "unsupported conversion")
            else:
                require(n["castKind"]=="LValueToRValue" and
                        (t==typ(child) or (t in WORD and typ(child) in WORD)),"implicit conversion")
            return expr(child,sort)
        if k=="ParenExpr":
            return expr(single(n,k),sort)
        if k=="DeclRefExpr":
            d = n["referencedDecl"]
            if d["kind"]=="EnumConstantDecl":
                key = d["name"]
                require(d["id"]==enums[key]["id"],"unknown constant")
                if key=="CM_BATCH_MAX" and sort=="word":
                    return "(64 : UInt64)"
                require(sort=="tag" and key in order,"unexpected enum")
                return "."+TAGS[order.index(key)]
            name = names[d["id"]]
            require((sort=="word" and t in WORD) or (sort=="test" and name=="drain" and t=="_Bool"),
                    "incorrect variable type")
            return name
        if k=="MemberExpr":
            parent = single(n,k)
            require(parent["kind"]=="DeclRefExpr" and parent["referencedDecl"]["id"]==args[0]["id"]
                    and not n["isArrow"] and t in WORD and sort=="word","field access")
            return {"cap":"cap","age_ns":"age"}[n["name"]]
        if k=="IntegerLiteral":
            v = int(n["value"])
            require(sort=="word" and (t in WORD or (t=="int" and v<=2147483647)) and
                    0<=v<2**64,"out of range constant")
            return f"({v} : UInt64)"
        if k=="BinaryOperator":
            a,b = sub
            op = n["opcode"]
            if op=="-" and t in WORD and sort=="word":
                return "("+expr(a,"word")+" - "+expr(b,"word")+")"
            require(t=="int" and sort=="test","unexpected binary operator")
            if op=="||":
                return "("+expr(a,"test")+" ∨ "+expr(b,"test")+")"
            x,y = expr(a,"word"),expr(b,"word")
            if op in {">",">="}:
                x,y = y,x
            rel = {"==":"=",">":"<","<":"<",">=":"≤","<=":"≤"}[op]
            return f"({x} {rel} {y})"
        if k=="ConditionalOperator" and sort=="word" and t in WORD:
            test,a,b = sub
            return f'(if {expr(test,"test")} then {expr(a,"word")} else {expr(b,"word")})'
        if k=="CompoundLiteralExpr" and t=="CMDecision" and sort=="decision":
            init = single(n,k)
            require(init["kind"]=="InitListExpr" and typ(init)=="CMDecision","initializer")
            a,b,c = children(init)
            return f'⟨{expr(a,"word")}.toNat,{expr(b,"word")}.toNat,{expr(c,"tag")}⟩'
        raise ValueError("unsupported policy expression "+k)

    def reply(n):
        return expr(single(n,"ReturnStmt"),"decision")

    order_local = []
    rows = children(body)
    lines = []
    for n in rows[:-1]:
        if n["kind"]=="IfStmt":
            test,ret = children(n)
            lines.append(f'if {expr(test,"test")} then {reply(ret)} else')
        else:
            var = single(n,"DeclStmt")
            name = var["name"]
            require(typ(var)=="const uint64_t" and var["init"]=="c" and name in LOCAL
                    and name not in order_local and not var.get("storageClass"),"local")
            lines.append("let "+name+" := "+expr(single(var,"VarDecl"),"word"))
            names[var["id"]] = name
            order_local.append(name)
    lines.append(reply(rows[-1]))
    return "\n  ".join(lines)


def emit(path):
    raw = clv.run([clv.frontend.CLANG,*mutex.CC,"-Xclang","-ast-dump=json","-fsyntax-only",
                   "runtime/dispatch.c"],path)
    return ("""namespace Dispatch
-- Extracted from the typed Clang AST of decide in runtime/dispatch.c.
def extracted (cap age ready oldest now : UInt64) (drain : Bool) : Decision :=
  """+translate(json.loads(raw))+"""

theorem extracted_exact (cap age ready oldest now : UInt64) (drain : Bool) :
    extracted cap age ready oldest now drain =
      decidePoll ⟨cap.toNat,age.toNat⟩ ready.toNat oldest.toNat now.toNat drain := by
  exact exact_word cap age ready oldest now drain
end Dispatch
""").encode()
