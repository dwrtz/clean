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

NAMES = ["CM.Witness.sound","CM.Witness.serial","CM.BatchWitness.certified","CM.BatchWitness.non_atomic"]
SOURCES = ["evidence/table/Checked.lean","core/Shard.lean","core/History.lean",
           "tests/Witness.lean","tests/BatchWitness.lean"]


def inputs(raw):
    batches,orders=raw["histories"],raw["orders"]
    require(raw["schema"]==1 and raw["fields"]=="put key input ok output".split(),
            "history schema mismatch")
    require(len(batches)==len(orders)==128,"incomplete histories")
    good=[]
    for i,((width,calls),order) in enumerate(zip(batches,orders)):
        require(len(calls)==7 and all(len(tag)==2 for tag in order),"bad dimensions")
        fields=[i,width]
        for idx,(start,stop,items) in enumerate(calls):
            require(len(items)==(3 if idx==6 else 5) and all(len(item)==5 for item in items),
                    "incorrect call size")
            fields.extend([start,stop])
            fields.extend(x for row in items for x in row)
        fields.extend(x for pair in order for x in pair)
        require(all(type(x) is int and 0<=x<2**64 for x in fields),"invalid unsigned word")
        good.append(fields)

    # The final batch reads distinct keys and never writes. Reversing
    # two of its groups preserves all values, but violates shard order.
    multi=good[1]
    require(multi[-4:]==[6,0,6,1],"expected two final groups")
    first=good[0]
    def edit(i,val,source=first):
        xs=source.copy()
        xs[i]=val
        return xs
    put=next(j for j in range(4,4+5*5,5) if first[j]==1)
    result=2+27*6+2+4
    bad=dict(duplicate_group=first[:-2]+first[-4:-2],
             nonexistent_caller=edit(-2,7),invalid_shard=edit(-1,1),
             missing_group=first[:-2],half_tag=first[:-1],
             descending_read_groups=multi[:-4]+multi[-2:]+multi[-4:-2],
             premature_final=first[:181]+first[-2:]+first[181:-2],
             invalid_width=edit(1,16),duplicate_clock=edit(2,first[29]),
             reversed_interval=edit(3,first[2]),
             wrong_read_value=edit(result,first[result]^1),
             wrong_read_status=edit(result-1,1-first[result-1]),
             wrong_write_echo=edit(put+4,first[put+4]^1),
             failed_write=edit(put+3,0))
    # A consistent value rename preserves serializability. It must still
    # fail the separate structural counterexample check for recorded trace 3.
    bad["renamed_example_3"]=[777777 if x==1311 else x for x in good[3]]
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
    archive = (ROOT/"evidence/batch-histories.json").read_bytes()
    evidence = json.loads(archive)
    good,bad = inputs(evidence)
    modules = [(ROOT/file).read_bytes() for file in SOURCES]
    # Reuse the M11 proof that the pure interpreter steps satisfy CM.Spec.
    oracle,sep,_ = modules[-2].partition(b"#print axioms CM.Witness.sound")
    require(sep,"missing M11 serial oracle")
    modules[-2]=oracle
    base = json.loads((ROOT/"evidence/table/receipt.json").read_bytes())
    require(base["artifacts"]["Checked.lean"]==sha(modules[0]),"stale sequential model")
    require(set(evidence["artifacts"])=={"unit.o","allocator.o","batch.o"},"object list mismatch")
    for name,hashcode in evidence["artifacts"].items():
        path = ROOT/"evidence"/("batch" if name=="batch.o" else "table")/name
        if name!="batch.o" or path.exists():
            require(sha(path.read_bytes())==hashcode,"different object "+name)
    program = b"\n".join(modules)
    data = "".join(" ".join(map(str,line))+"\n" for line in [*good,*bad.values()]).encode()
    with TemporaryDirectory() as temp:
        d = Path(temp)
        (d/"BatchWitness.lean").write_bytes(program)
        toolchain = clv.tools(d)
        p = subprocess.run([clv.LEAN,*clv.LEAN_FLAGS,"--run","BatchWitness.lean"],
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
    return dict(status="pass",histories=len(good),calls=7*len(good),observations=33*len(good),
                groups=sum(map(len,evidence["orders"])),whole_batch_counterexample=3,rejected=list(bad),
                audit=checks,archive=sha(archive),program=sha(program),stdin=sha(data),
                lean=toolchain["lean"])


if __name__=="__main__":
    print(json.dumps(run(),sort_keys=True))
