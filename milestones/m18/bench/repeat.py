"""Compare both raw M12 measurements without selecting preferred rounds."""
import argparse
from collections import Counter
from itertools import combinations
import json
from statistics import median
import sys

sys.dont_write_bytecode=True
import run
from run import HERE, require

METHODS=run.NAMES
TASKS={"uniform":"Uniform","hot":"Hot key","growth":"Growth"}


def percentile(hist,p):
    """Independent nearest-rank computation on pooled integer samples."""
    target=(p*hist.total()+99)//100
    for elapsed,frequency in sorted(hist.items()):
        target-=frequency
        if target<=0:
            return elapsed
    raise ValueError("insufficient samples")


def summarize(record,oracle):
    """Verify the archived analysis, then recompute displayed values separately."""
    require(record["workers"]==run.WIDTHS,"unexpected set of workers")
    config=record["config"]
    require(config["build"]["script"]==run.digest(HERE/"run.py") and
            config["build"]["files"]["timing.c"]==run.digest(HERE/"timing.c") and
            config["traces"]==oracle and config["implementations"]==METHODS and
            config["rounds"]==run.ROUNDS and config["row_fields"]==run.COLUMNS,
            "source, trace or parameter mismatch")
    raw=record["raw"]
    require(record["results"]==run.analyze(raw,record["workers"],oracle,False),
            "statistics inconsistent with timing rows")
    rates={}
    latencies={}
    orders={}
    for phase,r,task,n,method,elapsed,_,_,calls,_,_,_,_,bins in raw:
        if r<0:
            continue
        orders.setdefault((phase,task,n,r),[]).append(method)
        key=(task,n,method)
        if phase=="throughput":
            rates.setdefault(key,{})[r]=calls*1000/elapsed
        else:
            latencies.setdefault(key,Counter()).update(dict(bins))
    for phase,count in run.ROUNDS.items():
        for task in TASKS:
            for n in record["workers"]:
                seq=[orders[phase,task,n,r] for r in range(count)]
                require(all(sorted(o)==sorted(METHODS) for o in seq),"incomplete trial")
                for m in METHODS:
                    require(set(Counter(o.index(m) for o in seq).values())=={count//5},
                            "position imbalance")
                for left,right in combinations(METHODS,2):
                    require(sum(o.index(left)<o.index(right) for o in seq)==count//2,
                            "pair order imbalance")
    summary={}
    for key,observations in rates.items():
        task,n,m=key
        reported=record["results"][task][str(n)][m]
        speed=median(observations.values())
        tail={f"p{p}":percentile(latencies[key],p) for p in (50,95,99)}
        require(speed==reported["Mops_s"]["median"] and
                all(tail[p]==reported["call_ns"][p] for p in tail),"rate or latency differs")
        summary[key]=entry={"rate":speed,"p99":tail["p99"]/1000}
        for col,control in (("vs_M11",n),("vs_single_M11",1)):
            ratios=[speed/rates[task,control,"M11"][r] for r,speed in observations.items()]
            entry[col]=median(ratios)
            entry[col+"_wins"]=sum(x>1 for x in ratios)
            require(abs(median(ratios)-reported[col]["median"])<1e-9,"wrong paired ratio")
    return summary


def display(first,second):
    for task,title in TASKS.items():
        print("### "+title+"\n")
        print("| Workers | API | Mreq/s | vs same-width M11 | vs single M11 | Wins vs single | Call p99, µs |")
        print("|---:|---|---:|---:|---:|---:|---:|")
        for n in run.WIDTHS:
            for method in METHODS:
                key=task,n,method
                def both(name,fmt):
                    return " / ".join(format(v[key][name],fmt) for v in (first,second))
                print("|",n,"|",method,"|",both("rate",".2f"),"|",both("vs_M11",".2f"),
                      "|",both("vs_single_M11",".2f"),"|",both("vs_single_M11_wins","d"),
                      "|",both("p99",".3f"),"|")
        print()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check",action="store_true")
    args=p.parse_args()
    a,b=[json.loads((HERE/f).read_bytes()) for f in ("results.json","replication.json")]
    require(a["config"]==b["config"] and a["runner_sha256"]==b["runner_sha256"],
            "different build, schedule parameters or input model")
    require(a["host"]==b["host"] and a["raw"]!=b["raw"],"different hosts or duplicate samples")
    oracle=run.model()
    one,two=summarize(a,oracle),summarize(b,oracle)
    require(len(one)==len(two)==60,"incomplete comparison")
    if args.check:
        print(json.dumps(dict(status="pass",replayed=True,recorded_cases=len(one),
                              runs=2,identical_runner=True),sort_keys=True))
    else:
        display(one,two)


if __name__=="__main__":
    main()
