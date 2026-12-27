"""Replay both archives, inspect reliability across trials and find the tested frontier."""
import argparse
from collections import Counter
import json
import run

def read(name):
    data=json.loads((run.HERE/name).read_bytes())
    rows=run.analyze(data["raw"],data["config"]["traces"],False)
    run.require(rows==data["results"],"summary mismatch")
    # Each policy gets each position in the block once per workload and load.
    positions=Counter()
    for j,(trial,traffic,rate,method,*obs) in enumerate(data["raw"]):
        if trial>=0:
            positions[traffic,rate,method,j%len(run.METHODS)]+=1
    run.require(len(positions)==len(rows)*run.ROUNDS and set(positions.values())=={1},
                "unbalanced block order")
    return data,{(x["traffic"],x["method"],x["rate"]):x for x in rows}

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check",action="store_true")
    a=cli.parse_args()
    d1,r1=read("results.json")
    d2,r2=read("replication.json")
    run.require(d1["config"]==d2["config"] and d1["host"]==d2["host"]
                and r1.keys()==r2.keys() and d1["raw"]!=d2["raw"],"replication mismatch")
    count=sum(x["count"]*run.ROUNDS for x in r1.values())*2
    if a.check:
        print(json.dumps(dict(status="pass",recorded_cases=len(r1),runs=2,rounds=run.ROUNDS,
                              requests=count,identical_runner=True,replayed=True),sort_keys=True))
        return
    print("Two runs, %d requests. Rates in Mreq/s. A dash means none passed."%count)
    print("Traffic | Policy | >=8 of 9 trials in both runs | >=5 of 9 in both runs")
    for traffic in run.TRAFFIC:
        for method in run.METHODS:
            def passing(n):
                return [str(rate/1000) for rate in run.RATES
                        if all(d[traffic,method,rate/1000]["pass_rounds"]>=n for d in (r1,r2))]
            print(" | ".join([traffic,method,*[", ".join(passing(n)) or "-" for n in (8,5)]]))

if __name__=="__main__":
    main()
