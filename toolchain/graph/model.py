"""Untrusted proposal search. Only the graph and the worker limit reach it."""
from dataclasses import dataclass
import os
from pathlib import Path
import subprocess
import tempfile
from verify import kernel, check, library, HERE, ROOT, agent
import optimize


def number(s):
    check(s.isascii() and s.isdigit() and len(s)<=6,"expected a small unsigned integer")
    return str(int(s))


def parse(text):
    nodes = []
    out = None
    for line in text.strip().splitlines():
        words=line.split("#")[0].split()
        if not words:
            continue
        check(out is None,"instructions after outputs")
        op,*args=words
        if op=="output" and args:
            out = [int(number(i)) for i in args]
        elif op=="read" and len(args)==2 and args[1] in ("here","west","east","north","south","half","halfNext"):
            nodes.append(f".map (.input {number(args[0])} .{args[1]})")
        elif op=="constant" and len(args)==1:
            nodes.append(f".map (.literal {number(args[0])})")
        elif op in ("dense","sparse","width","odd") and not args:
            nodes.append(".map ."+op)
        elif op in ("sqrt","exp","abs","neg") and len(args)==1:
            nodes.append(f".map (.unary .{op} {number(args[0])})")
        elif op in ("sum","maximum") and len(args)==1:
            nodes.append(f".reduce .{'sum' if op=='sum' else 'max'} {number(args[0])}")
        elif op in ("add","sub","mul","div","max","min") and len(args)==2:
            nodes.append(f".map (.binary .{op} {number(args[0])} {number(args[1])})")
        else:
            raise ValueError("unsupported node "+op)
    check(nodes and len(nodes)<=32 and out and len(out)<=4, "invalid graph size")
    return ".graph ⟨["+", ".join(nodes)+"], "+str(out)+"⟩"


def arm(text,workers):
    items=text.split(",")
    if text in ("plain","panel"):
        return "."+text
    kind,*args=items
    check(kind in ("depth","maps") and len(args)==(3 if kind=="depth" else 5),"unsupported schedule")
    size,micro,threads=map(number,args[-3:])
    check(1<=int(threads)<=workers<=2, "worker limit")
    tls=str(threads=="2").lower()
    if kind=="depth":
        return f"(.depth {size} {micro} {tls})"
    fused,order=args[:2]
    check(fused in ("fuse","split") and order in ("plane","cell"), "unsupported layout")
    return f"(.rows {str(fused=='fuse').lower()} {str(order=='cell').lower()} {size} {micro} {tls})"


@dataclass(frozen=True)
class Schedule:
    text: str
    workers: int

    def lean(self):
        words=self.text.split(":")
        if len(words)==1:
            return ".one "+arm(self.text,self.workers)
        check(len(words)==5 and words[0]=="if" and words[1] in ("rows","cols","depth"),
              "expected if:axis:cut:small:large")
        _,axis,cut,s,l=words
        return f".switchOn .{axis} {number(cut)} {arm(s,self.workers)} {arm(l,self.workers)}"


def search(metric,workers):
    # One fixed search space per graph family. No identifiers, workloads
    # or held-out samples are available at this point.
    if metric:
        choices=dict(panel="panel",depth="depth,64,4,1",wide="depth,128,8,1",
                     dispatch="if:depth:32:panel:depth,64,4,1")
        if workers==2:
            choices["workers"]="if:rows:32:depth,64,4,1:depth,64,4,2"
    else:
        choices=dict(fused="maps,fuse,plane,128,8,1",interleaved="maps,fuse,cell,64,4,1",
                     tiled="maps,split,plane,128,16,1",
                     dispatch="if:cols:32:plain:maps,fuse,plane,64,16,1")
        if workers==2:
            choices["workers"]="if:rows:32:maps,fuse,plane,128,8,1:maps,fuse,plane,128,8,2"
    return choices


def generate(spec, schedules, screen=True):
    text = [library(True).decode(),"open CLean.Graph", "def model : Spec := "+spec]
    for q in schedules:
        if screen:
            text.append('#eval show IO Unit from do\n  unless model.valid && admissible model ('+q.lean()+
                        ') do throw <| IO.userError "unsupported graph or schedule"')
        text.append('#eval IO.println (Source.render model ('+q.lean()+') ++ "___END___")')
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/"Generate.lean"
        path.write_text("\n".join(text)+"\n")
        proc=subprocess.run([os.environ.get("LEAN","lean"),"-j2","-s65536","-DwarningAsError=true",path],
                            text=True,capture_output=True,timeout=60)
        check(proc.returncode==0,(proc.stdout+proc.stderr)[-1200:])
    segments=proc.stdout.split("___END___\n")
    check(len(segments)==len(schedules)+1 and not segments[-1],"unexpected C generator output")
    return [s.encode() for s in segments[:-1]]


class Model:
    def __init__(self, project, plans=(), workers=2):
        check(workers in (1,2),"worker limit")
        self.metric=not (project/"graph.txt").exists()
        self.owner={f:(project/f).read_bytes() for f in ("Goal.lean","scalar.h","oracle.h","suite.json")}
        self.header=self.owner["scalar.h"]
        if self.metric:
            self.owner["shape.h"]=(project/"shape.h").read_bytes()
            self.owner["Goal.lean"]=(b"namespace Owner\n"+self.owner["Goal.lean"]+
                b"end Owner\ndef requested : CLean.Graph.Spec := .metric Owner.requested\n")
            self.spec=".metric "+kernel.parse_scalar(self.header.decode()).lean()
            self.owner["test.c"]=(HERE.parent/"numeric/test.c").read_bytes()
        else:
            self.owner["graph.txt"]=(project/"graph.txt").read_bytes()
            self.spec=parse(self.owner["graph.txt"].decode())
            self.owner["test.c"]=(HERE/"test.c").read_bytes()
        self.owner["data.py"]=(HERE.parent/"numeric/data.py").read_bytes()
        choices=({f"plan{i}":p for i,p in enumerate(plans)} if plans else search(self.metric,workers))
        self.pool={k:Schedule(p,workers) for k,p in {"incumbent":"plain",**choices}.items()}
        check(len(set(self.pool.values()))==len(self.pool),"duplicate plans")
        self.sources=dict(zip(self.pool.values(),generate(self.spec,self.pool.values())))
        check(self.sources[self.pool["incumbent"]]==self.header,"noncanonical owner scalar C")
        self.flags=[*optimize.FLAGS,"-mcpu=native","-fno-fast-math","-ffp-contract=off","-pthread"]

    def owner_proof(self):
        rendering=("change inputC = CLean.Numeric.C.original _\n    unfold CLean.Numeric.C.original CLean.Numeric.C.prologue"
                   if self.metric else "simp only [parsed, Source.original, Source.render]")
        return f"""open CLean.Graph CLean.Certificate
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
def parsed : Spec := {self.spec}
theorem original : Initial requested inputC := by
  have same : parsed = requested := by first | decide +kernel | fail "scalar graph differs from owner"
  rw [← same]
  constructor
  · first | decide +kernel | fail "invalid storage dependency or output"
  · {rendering}
    apply matchText
    first | decide +kernel | fail "scalar C round trip"
"""

    def witness(self,q):
        body = ("unfold CLean.Numeric.C.original CLean.Numeric.C.prologue"
                if self.metric and q.text=="plain" else "skip")
        return f"""open CLean.Graph CLean.Certificate
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
def plan : Plan := {q.lean()}
theorem accepted : Contract requested inputC outputC := by
  apply certify requested inputC outputC plan original
  · first | decide +kernel | fail "illegal schedule or dispatch arm"
  · have same : requested = parsed := by decide +kernel
    rw [same]
    simp only [Source.render, parsed, plan]
    {body}
    apply matchText
    first | decide +kernel | fail "scheduled C round trip"
"""
