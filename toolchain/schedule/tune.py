#!/usr/bin/env python3
"""Compare verified schedules against an existing C kernel on Apple Silicon."""
import argparse
import json
import os
from pathlib import Path
import platform
import random
import re
import secrets
import shutil
import subprocess
import tempfile
import time

import tiles
import product
from tiles import HERE, agent, check, prove
from prove import ROOT, digest, save
import optimize
from optimize import BASE, files, validate


PROJECTS = {"scan":tiles.Scan, "product":product.Product}


def machine():
    return {f:digest(HERE/f) for f in ("Tiles.lean","Kernel.lean","tiles.py","tune.py",
                                      "product.py","Grid.lean","Product.lean")}


def unique(run):
    """The first proposal for each binary represents it in both timing phases."""
    seen = {}
    aliases = {}
    for name in run["order"]:
        a = run["attempts"][name]
        if a["tested"]:
            binary = a["artifact"]
            if binary in seen:
                aliases[name] = seen[binary]
            else:
                seen[binary] = name
    return aliases


def scored(run):
    # Keep all original proof outcomes. Only aliases are absent from the
    # timing matrix. A separate header never inherits another's proof.
    aliases = unique(run)
    check(aliases==run["aliases"],"different executable grouping")
    names = [k for k in run["order"] if k not in aliases]
    return dict(run,order=names,attempts={k:run["attempts"][k] for k in names})


def verifier_files(tool):
    """Cover the Darwin launcher's actual seed and checker modules as well."""
    result = {"driver": digest(tool)}
    if tool.read_bytes().startswith(b"#!/bin/sh"):
        stage = re.search(r'/((?:darwin\.)[a-zA-Z0-9]+)" && pwd',tool.read_text())
        check(stage, "unrecognized verifier wrapper")
        root = tool.parent/stage[1]
        result.update(seed=digest(root/"seed"), modules=files(root/"verify"))
    return result


def experiment(project, job, budget, reference=None, plans=(), kind="scan"):
    agent.frozen()
    start = time.monotonic()
    deadline = start+budget
    check(platform.system()=="Darwin" and platform.machine()=="arm64","requires Apple Silicon")
    cc = shutil.which(os.environ.get("CC","clang"))
    lean = os.getenv("LEAN","lean")
    verifier = Path(os.getenv("CLEAN",ROOT/"build/clean")).resolve()
    check(cc and verifier.is_file(),"build CLean and install Clang first")
    model = PROJECTS[kind](project,plans)
    owner,pool,header = model.owner,model.pool,model.header
    if reference:
        check(header==reference.read_bytes(),"incumbent differs from supplied header")
    info = subprocess.check_output([cc,"-###","-mcpu=native","-c","-x","c","/dev/null"],
                                   text=True,stderr=subprocess.STDOUT)
    cpu = re.search(r'"-target-cpu" "([^"]+)"',info)
    check(cpu,"unknown target")
    run = dict(incumbent=agent.sha(header),cpu=cpu[1],host=platform.platform(),
               started=time.strftime("%FT%TZ",time.gmtime()),budget_s=budget,
               compiler=subprocess.check_output([cc,"--version"],text=True).splitlines()[0],
               lean=subprocess.check_output([lean,"--version"],text=True).strip(),
               verifier=verifier_files(verifier),scan=agent.machine(),scheduler=machine(),
               plans=list(plans),kind=kind,python=platform.python_version(),
               flags=model.flags,sanitizer=agent.SAN,policy=agent.policy(owner),
               owner={k:agent.sha(v) for k,v in owner.items()},
               order=list(pool),attempts={},screen=[],confirmation=[])
    print(job,flush=True)

    def record():
        run["elapsed_s"] = round(time.monotonic()-start,4)
        save(job/"run.json",run)

    def intact():
        check(verifier_files(verifier)==run["verifier"] and machine()==run["scheduler"]
              and agent.machine()==run["scan"],"changed optimizer or verifier")
        if "frozen" in run:
            check(json.loads((job/"freeze.json").read_text())==run["frozen"],"stale finalist")
        for name in pool:
            validate(run,job,name)

    seeds,streams = set(),set()

    def measure(phase, group):
        intact()
        names = list(group)
        rounds = run["policy"]["screen" if phase=="screen" else "pairs"]
        for j in range(rounds):
            k = j%len(group)
            if not k:
                random.SystemRandom().shuffle(names)
            order = names[k:]+names[:k]
            for task in run["policy"]["tasks"]:
                seed = secrets.randbits(64)
                while seed in seeds:
                    seed = secrets.randbits(64)
                seeds.add(seed)
                n = run["policy"]["sizes"][task]
                data = agent.generate(job/BASE/"input",phase,task,n,seed,deadline)
                key = agent.sha(data)
                check(key not in streams or phase=="screen","confirmation reused input bytes")
                streams.add(key)
                ns,results = {},set()
                for name in order:
                    validate(run,job,name)
                    output = subprocess.check_output(["./test",str(n)],cwd=job/name,input=data,
                                                     timeout=deadline-time.monotonic())
                    elapsed,checksum = output.decode().split()
                    ns[name] = int(elapsed)
                    results.add(checksum)
                    validate(run,job,name)
                check(len(results)==1,"different timed results")
                run[phase].append(dict(task=task,order=order,seed=seed,data=key,
                                       checksum=results.pop(),ns=ns))
                record()

    try:
        for name,q in pool.items():
            d = job/name
            src = model.prepare(d,q)
            entry = dict(inputs=files(src),tested=False,verified=False,plan=q.lean())
            run["attempts"][name] = entry
            record()
            entry["tested"] = agent.build(d,cc,run["flags"],deadline)
            entry["test_log"] = digest(d/"test.log")
            if entry["tested"]:
                entry["artifact"] = digest(d/"test")
            else:
                entry["failure"] = "native or sanitizer test failed"
            validate(run,job,name)
            record()
        run["aliases"] = unique(run)
        group = [k for k in scored(run)["order"] if run["attempts"][k]["tested"]]
        check(BASE in group,"incumbent failed native testing")
        measure("screen",group)
        for name,entry in run["attempts"].items():
            if entry["tested"]:
                started = time.monotonic()
                try:
                    proof = prove.verify(job/name,deadline)
                except (ValueError,OSError,subprocess.SubprocessError):
                    entry.update(failure="proof interrupted",proof_seconds=round(time.monotonic()-started,4))
                    log = job/name/"proof.log"
                    if log.is_file():
                        entry["proof_log"] = digest(log)
                    raise
                agent.bind_proof(job/name,entry,proof)
                validate(run,job,name)
                print(name,entry.get("failure","proved"),entry["proof_seconds"],"s",flush=True)
                record()
        challenger = optimize.select(scored(run))["challenger"]
        if challenger:
            pair = [BASE,challenger]
            run["frozen"] = {k:run["attempts"][k]["artifact"] for k in pair}
            save(job/"freeze.json",run["frozen"])
            record()
            print("frozen",challenger,flush=True)
            measure("confirmation",pair)
        intact()
        check(time.monotonic()<=deadline,"budget exhausted")
        run["result"] = optimize.decide(scored(run))
    except (ValueError,OSError,subprocess.SubprocessError) as error:
        run["result"] = dict(decision="KEEP",reason=str(error),incomplete=True)
        raise
    finally:
        record()
        (job/"run.sha256").write_text(digest(job/"run.json")+"\n")
    return run


def replay(project,job,reprove=False,reference=None):
    agent.frozen()
    check(digest(job/"run.json")== (job/"run.sha256").read_text().strip(),"changed run")
    run = json.loads((job/"run.json").read_text())
    check(not run["result"].get("incomplete"),"incomplete run")
    check(run["kind"] in PROJECTS, "unknown project kind")
    model = PROJECTS[run["kind"]](project,run["plans"])
    owner,pool = model.owner,model.pool
    check(run["scheduler"]==machine() and run["scan"]==agent.machine(),"changed machinery")
    check(run["owner"]=={k:agent.sha(v) for k,v in owner.items()} and
          run["flags"]==model.flags and run["sanitizer"]==agent.SAN and
          run["policy"]==agent.policy(owner),"changed project or evaluation")
    check(run["order"]==list(pool) and set(pool)==set(run["attempts"]),"changed search")
    check(run["incumbent"]==agent.sha(model.header) and
          (reference is None or digest(reference)==run["incumbent"]),"different incumbent")
    check(run["result"]==optimize.decide(scored(run)),"changed decision")
    check(run["elapsed_s"]<=run["budget_s"],"over budget")
    if "frozen" in run:
        check(json.loads((job/"freeze.json").read_text())==run["frozen"],"changed freeze")
    deadline = time.monotonic()+600
    live = (job/BASE/"input").is_dir()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name,q in pool.items():
            d = job/name
            entry = run["attempts"][name]
            src = model.prepare(work/name,q)
            check(files(src)==entry["inputs"] and q.lean()==entry["plan"],"changed proposal")
            check("test_log" in entry and entry["tested"]==("artifact" in entry)
                  and entry["tested"]==("proof_log" in entry and "proof_seconds" in entry),
                  "missing test or proof attempt")
            if live:
                validate(run,job,name)
            else:
                for f in ("kernel.h","Proposal.lean"):
                    check(digest(d/f)==entry["inputs"][f],"changed source or proof")
            for key,f in (("proof_log","proof.log"),("test_log","test.log")):
                if key in entry:
                    check(digest(d/f)==entry[key],"changed log")
            receipt = d/("proof/verified" if live else "verified")
            check(receipt.exists()==entry["verified"],"receipt mismatch")
            if entry["verified"]:
                check(entry["tested"] and entry["receipt"]==digest(receipt) and
                      entry["snapshot"]=={k:v for k,v in entry["inputs"].items() if k!="run.clean"},
                      "different proof snapshot")
            if reprove and entry["tested"]:
                check(prove.verify(work/name,deadline)["ok"]==entry["verified"],"changed proof result")
                check(agent.build(work/name,os.getenv("CC","clang"),run["flags"],deadline),
                      "native replay failed")
                print("reproduced",name,flush=True)
        seen = set()
        for phase in ("screen","confirmation"):
            for row in run[phase]:
                task = row["task"]
                n = run["policy"]["sizes"][task]
                data = agent.generate(work/BASE/"input",phase,task,n,row["seed"],deadline)
                check(agent.sha(data)==row["data"] and
                      (phase=="screen" or row["data"] not in seen),"different or reused input")
                seen.add(row["data"])
                if reprove:
                    for name in row["order"]:
                        output = subprocess.check_output(["./test",str(n)],cwd=work/name,input=data,
                                                         timeout=deadline-time.monotonic())
                        check(output.decode().split()[1]==row["checksum"],"changed timed result")
    return run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project",type=Path)
    parser.add_argument("--kind",choices=list(PROJECTS),help="default scan, inferred on replay")
    parser.add_argument("--incumbent",type=Path,help="require this exact baseline header")
    parser.add_argument("--plan",action="append",default=[],
                        help="replace default challengers, e.g. 0,2,1,3+interleave+pipeline or ikj (repeatable)")
    parser.add_argument("--budget",type=int,default=240,help="seconds, including proofs")
    parser.add_argument("--out",type=Path,help="new job directory")
    parser.add_argument("--replay",type=Path,help="reconstruct a live or packed run")
    parser.add_argument("--reprove",action="store_true",help="also repeat proofs and native tests")
    parser.add_argument("--pack",type=Path,help="new archive directory")
    args = parser.parse_args()
    if args.replay:
        check(not args.out and not args.plan and not args.kind,"replay cannot change outputs or plans")
        job = args.replay.resolve()
        run = replay(args.project,job,args.reprove,args.incumbent)
    else:
        check(args.budget>0 and not args.reprove,"need positive budget, --reprove needs --replay")
        if args.out:
            job = args.out.resolve()
            job.mkdir(parents=True)
        else:
            job = Path(tempfile.mkdtemp(prefix="schedule-",dir=ROOT/"build"))
        run = experiment(args.project,job,args.budget,args.incumbent,args.plan,args.kind or "scan")
    if args.pack:
        check((job/BASE/"input").is_dir(),"packing requires live evidence")
        agent.pack(job,args.pack,run)
    print(json.dumps(run["result"],indent=2))


if __name__=="__main__":
    try:
        main()
    except (ValueError,OSError,subprocess.SubprocessError) as error:
        raise SystemExit(str(error)) from error
