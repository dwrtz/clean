"""Prove claims about defective variants false on concrete valid inputs.

No submitted Proof.lean file is used. No defective C is executed natively.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from core import frontend, ir, emit
import clv

COPY = "cl_copy(p, s->data, s->len);"
FREE = "        cl_free(s->data);"
CHECK = "if (p == 0)\n            return false;"
TESTS = {
    "lost_owner": ("stack","push",True,[(FREE,"")],"fault"),
    "double_release": ("stack","push",True,[(FREE,FREE+" cl_free(s->data);")],"fault"),
    "stale_alias": ("stack","push",True,[
        (COPY, "size_t *old = s->data;\n        "+COPY),
        ("s->data = p;", "s->data = p;\n        s->data[0] = old[0];")],"fault"),
    "copy_past_end": ("stack","push",True,[(COPY,"cl_copy(p, s->data, s->len + 1);")],"fault"),
    "unchecked_null": ("stack","push",False,[(CHECK,"")],"fault"),
    "abandoned_fresh": ("stack","push",True,[(COPY,"return false;\n        "+COPY)],"pending"),
    "discard_on_destroy": ("counters","destroy",True,[("    cl_free(c->bins);\n    c->bins = 0;","    c->bins = 0;")],"fault"),
    "noop_destroy": ("counters","destroy",True,[("    cl_free(c->bins);\n    c->bins = 0;\n    c->width = 0;","")],"drain"),
    "denial_corrupts_length": ("stack","push",False,[(CHECK,"if (p == 0) { s->len = 0; return false; }")],"rollback")
}


def witness(why):
    if why == "fault":
        return """  have stops : body f (init specimen decision) = none := by rfl
  rw [stops] at run
  contradiction"""
    if why == "pending":
        return """  have leak : CL.Meets (fun (u : State) (_ : Bool) => u.a.p_s.f_data.tmp.isNone = true)
      (body f (init specimen decision)) := by
    rw [run]
    change t.a.p_s.f_data.tmp.isNone = true
    exact congrArg Option.isNone ok.1.1.1.1.2.1
  change false = true at leak
  contradiction"""
    if why == "drain":
        return """  have leaked : CL.Meets (fun (u : State) (_ : Bool) => u.a.p_c.f_bins.buf.size = 0)
      (body f (init specimen decision)) := by
    rw [run]
    exact ok.2.2.1
  change 1 = 0 at leaked
  contradiction"""
    return """  have spec := ok.2
  have intact : t.a = specimen := by
    simp [post, specimen, decision] at spec
    exact spec.2
  have wrong : CL.Meets (fun (u : State) (_ : Bool) => u.a.p_s.f_len = 4)
      (body f (init specimen decision)) := by
    rw [run]
    change t.a.p_s.f_len = 4
    rw [intact]
    rfl
  change 0 = 4 at wrong
  contradiction"""


def generate():
    prefix, blocks, outputs, records = None, [], {}, {}
    for case,(project,fn,decision,edits,why) in TESTS.items():
        d = ROOT/"projects"/project
        source = (d/"unit.c").read_text()
        for a,b in edits:
            if source.count(a)!=1:
                raise ValueError("source context changed: "+a)
            source = source.replace(a,b)
        raw = source.encode()
        unit = frontend.extract(raw)
        ir.validate(unit)
        spec = (d/"Spec.lean").read_bytes()
        if clv.contract({"Spec.lean":spec}, unit) != (d/"contract.lock").read_bytes():
            raise ValueError("changed contract")
        if project=="stack":
            args={"s.data":[0]*4,"s.len":4,"s.cap":4,"x":7}
            leanarg="⟨⟨⟨1, 0, Buf.zero 4, none, false⟩, 4, 4⟩, 7⟩"
        else:
            args={"c.bins":[0],"c.width":1}
            leanarg="⟨⟨⟨1, 0, Buf.zero 1, none, false⟩, 1⟩⟩"
        try:
            state, ret = ir.run(unit,fn,args,permit=decision)
        except ir.Fault as err:
            if why not in ("pending","fault"):
                raise
            diagnostic = str(err)
        else:
            if why=="drain" and state['$live']==[1]:
                diagnostic="owner still live after destruction"
            elif why=="rollback" and not ret and state["s.len"]==0:
                diagnostic="failed operation changed length from 4 to 0"
            else:
                raise ValueError("missing counterexample")
        before,sep,body = emit.generate(unit,spec.decode(),"",audit=False).partition("namespace Project\n")
        if not sep or prefix is not None and before!=prefix:
            raise ValueError("unexpected generated prefix")
        prefix = before
        # Share just the identical semantics. Each generated unit has a private namespace.
        ns = "Case_"+case
        blocks.append(f"""namespace {ns}
{sep}{body}
namespace Project.F_{fn}
def specimen : Args := {leanarg}
def decision : Bool := {str(decision).lower()}

theorem refuted : ¬ Claim := by
  intro claim
  have hv : valid specimen := by
    simp [valid, allowed, specimen, Good, Obj.valid, invariant, Heap.ok, Heap.closed, Buf.ok, maxWord]
  obtain ⟨f,t,r,run,ok⟩ := claim specimen decision hv
{witness(why)}

#print axioms refuted
end Project.F_{fn}
end {ns}""")
        outputs[case+".c"] = raw
        records[case] = dict(project=project,function=fn,permit=decision,inputs=args,source=clv.sha(raw),
                             diagnostic=diagnostic, theorem=f"{ns}.Project.F_{fn}.refuted")
    code = (prefix + "\n\n".join(blocks) + "\n").encode()
    outputs["Refutations.lean"] = code
    with TemporaryDirectory() as t:
        path=Path(t)
        (path/"Refutations.lean").write_bytes(code)
        log=clv.run([clv.LEAN,*clv.LEAN_FLAGS,"Refutations.lean"],path).decode().splitlines()
        if len(log)!=len(records):
            raise ValueError(log)
        for r,line in zip(records.values(),log):
            if not line.startswith("'"+r["theorem"]+"' "):
                raise ValueError(line)
            suffix=line.split("' ",1)[1]
            if suffix=="does not depend on any axioms":
                r["axioms"]=[]
            elif suffix.startswith("depends on axioms: [") and suffix.endswith("]"):
                r["axioms"]=suffix.split("[",1)[1][:-1].split(", ")
                if set(r["axioms"])-clv.ALLOWED:
                    raise ValueError(line)
            else:
                raise ValueError(line)
    outputs["cases.json"]=clv.encode(records)
    return outputs


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--write",type=Path)
    args=parser.parse_args()
    files=generate()
    if args.write is not None:
        args.write.mkdir(exist_ok=False)
        for name,content in files.items():
            (args.write/name).write_bytes(content)
    elif files != {p.name:p.read_bytes() for p in (ROOT/"evidence/refutations").iterdir()}:
        raise ValueError("refutation evidence differs")
    print(len(TESTS), "negated claims checked by Lean")
