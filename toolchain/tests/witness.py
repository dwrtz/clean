"""Run a separately checked Lean replay of the archived native linearizations.

The sequential orders are data. No search code is imported. The Lean program
reads integers on standard input and checks the order, clocks and responses.
"""
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import clv
from clv import require, sha

NAMES = ["CM.Witness.sound","CM.Witness.serial","CM.Witness.certified"]
SOURCES = ["evidence/table/Checked.lean","core/Shard.lean","core/History.lean",
           "tests/Witness.lean"]


def inputs(raw):
    batches = raw["histories"]
    orders = raw["orders"]
    require(raw["schema"]==1 and raw["fields"]=="invoke return write key input ok output".split(),
            "unexpected history format")
    require(len(batches)==len(orders)==128,"incomplete histories")
    good = []
    for i,((width,rows),order) in enumerate(zip(batches,orders)):
        require(len(rows)==len(order)==12 and all(len(r)==7 for r in rows),"bad dimensions")
        trace = [i,width,*[x for row in rows for x in row],*order]
        require(all(type(x) is int and 0<=x<2**64 for x in trace),"bad trace field")
        good.append(trace)
    # Mutations remain well-formed sequences of integers. The checker must
    # reject each one, including a permutation that violates real-time order.
    def edit(j,value):
        xs = good[0].copy()
        xs[j] = value
        return xs
    head = good[0]
    out = 2+9*7+6
    status = 2+9*7+5
    bad = dict(duplicate_id=edit(-1,head[-2]), out_of_range_id=edit(-1,12),
               missing_id=head[:-1], reversed_order=head[:-12]+head[-12:][::-1],
               duplicate_time=edit(2+10*7,head[2+9*7]),
               reversed_interval=edit(3,head[2]),
               wrong_value=edit(out,head[out]^1), wrong_status=edit(status,1-head[status]),
               failed_nonzero_write=edit(2+5,0))
    require(head[4]==1 and head[7]==1,"write control drift")
    return good,bad


def audit(log):
    names = {}
    text = " ".join(log.split())
    for name in NAMES:
        pat = re.escape("'"+name+"' ")+r"(?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
        m = re.match(pat,text)
        require(m,"missing audit for "+name)
        used = set(m[1].split(", ")) if m[1] else set()
        require(used<=clv.ALLOWED,"unexpected axioms")
        names[name] = sorted(used)
        text = text[m.end():].strip()
    require(not text,"unexpected Lean output")
    return names


def run():
    clv.frozen()
    archive = (ROOT/"evidence/histories.json").read_bytes()
    evidence = json.loads(archive)
    good,bad = inputs(evidence)
    modules = [(ROOT/file).read_bytes() for file in SOURCES]
    base = json.loads((ROOT/"evidence/table/receipt.json").read_bytes())
    require(base["artifacts"]["Checked.lean"]==sha(modules[0]),"stale sequential model")
    for name,hashcode in evidence["artifacts"].items():
        require(name in {"unit.o","allocator.o","cmap.o"},"unknown object")
        path = ROOT/"evidence"/("map" if name=="cmap.o" else "table")/name
        if name!="cmap.o" or path.exists():
            require(sha(path.read_bytes())==hashcode,"different object "+name)
    program = b"\n".join(modules)
    data = "".join(" ".join(map(str,line))+"\n" for line in [*good,*bad.values()]).encode()
    with TemporaryDirectory() as temp:
        d = Path(temp)
        (d/"Witness.lean").write_bytes(program)
        toolchain = clv.tools(d)
        p = subprocess.run([clv.LEAN,*clv.LEAN_FLAGS,"--run","Witness.lean"],
                           cwd=d,input=data,stdout=subprocess.PIPE,timeout=120,check=True)
    log,sep,body = p.stdout.decode().partition("'CM.Witness.sound'")
    require(sep,"missing witness audit")
    model = json.loads((ROOT/"evidence/table/ir.json").read_bytes())
    require(clv.audit(model,log.encode())==base["axioms"],"sequential audit mismatch")
    prefix,sep,rows = (sep+body).partition("\nMATCH\n")
    require(sep,"no matched observations")
    checks = audit(prefix)
    results = ["MATCH",*rows.splitlines()]
    require(len(results)==len(good)+len(bad),"wrong observation count")
    for i,result in enumerate(results[:len(good)]):
        require(result=="MATCH","rejected recorded witness "+str(i))
    for name,result in zip(bad,results[len(good):]):
        require(result=="REJECT","accepted modified history "+name)
    return dict(status="pass",histories=len(good),observations=12*len(good),
                setup_writes=sum(7*x[1]*(x[0]%2) for x in good),rejected=list(bad),
                audit=checks,archive=sha(archive),program=sha(program),stdin=sha(data),
                lean=toolchain["lean"])


if __name__=="__main__":
    print(json.dumps(run(),sort_keys=True))
