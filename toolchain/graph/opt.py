"""Run and replay a ranked CLean experiment on Apple Silicon."""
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

from verify import (Session, HERE, ROOT, agent, prove, kernel, check, identity, inputs,
                    cold, write, digest, save, files, literal, NUMERIC, graph_requirements, library)
from model import Model
from rank import schedule, check_order
import optimize


def engine():
    kernel.frozen()
    pinned = ["verify.py","rank.py","model.py","opt.py","test.c","require.txt",
              "Lines.lean","Graph.lean","Code.lean","../numeric/frozen.json"]
    return {k:digest(HERE/k) for k in pinned}


def frozen():
    check(engine()==json.loads((HERE/"frozen.json").read_text()),"changed frozen optimizer")


def preflight(data):
    if data=="diagnostic\n":
        return False
    samples = re.findall(r"([\d.]+)% idle",data)
    check(len(samples)==3 and all(0<=float(x)<=100 for x in samples),"invalid CPU samples")
    return min(map(float,samples[1:]))>=85


def result(run):
    r=optimize.decide(run)
    if not preflight(run["load"]):
        r.update(decision="KEEP",reason="busy or diagnostic host")
    selected=r["challenger"] if r["decision"]=="PROMOTE" else "incumbent"
    r.update(selected=selected,selected_header=run["attempts"][selected]["inputs"]["kernel.h"])
    return r


def amounts(data):
    return {k:agent.sha(v) for k,v in data.items()}


def configuration(m,plans,workers,numeric):
    return dict(engine=engine(),plans=plans,workers=workers,numeric=numeric,flags=m.flags,
                owner=amounts(m.owner),policy=agent.policy(m.owner),order=list(m.pool),
                sanitizer=agent.SAN)


def setup(project,plans,workers,numeric):
    return kernel.Numeric(project,plans) if numeric else Model(project,plans,workers)


def verify_recipe(data):
    """Independently reconstruct all incremental snapshot bytes for archive replay."""
    extra={"Import.lean":b"import GraphOwner\n","Audit.lean":b"#print axioms accepted\n"}
    body=extra["Import.lean"]+literal("outputC",data["kernel.h"])+data["Certificate.lean"]+extra["Audit.lean"]
    hashes=amounts({**data,**extra})
    hashes["inputs.sha256"]=agent.sha("".join(f"{hashes[k]}  {k}\n" for k in sorted(hashes)).encode())
    recipe=(f'manifest {hashes["inputs.sha256"]} inputs.sha256\nmodule Proposal.lean\n'
            "append Import.lean\nsource outputC kernel.h\nappend Certificate.lean\n"
            "append Audit.lean\ndigest "+agent.sha(body)+"\naudit-embedded - 1\n")
    hashes["run.clean"]=agent.sha(recipe.encode())
    return hashes,agent.sha(body)


def compare(run,job,phase,group,deadline):
    seeds={r["seed"] for p in ("screen","confirmation") for r in run[p]}
    streams={r["data"] for p in ("screen","confirmation") for r in run[p]}
    names=list(group)
    for i in range(run["policy"]["screen" if phase=="screen" else "pairs"]):
        j=i%len(names)
        if not j:
            random.SystemRandom().shuffle(names)
        order=names[j:]+names[:j]
        for task,size in run["policy"]["sizes"].items():
            seed=secrets.randbits(64)
            while seed in seeds:
                seed=secrets.randbits(64)
            seeds.add(seed)
            data=agent.generate(job/"incumbent/input",phase,task,size,seed,deadline)
            h=agent.sha(data)
            check(h not in streams,"reused sample")
            streams.add(h)
            ns={}
            checksums=set()
            for name in order:
                optimize.validate(run,job,name)
                if phase=="confirmation":
                    check(run["attempts"][name]["verified"] and
                          json.loads((job/"freeze.json").read_text())==freeze(run),"stale finalist")
                elapsed,checksum=subprocess.check_output(["./test",str(size)],cwd=job/name,input=data,
                     timeout=deadline-time.monotonic()).decode().split()
                optimize.validate(run,job,name)
                ns[name]=int(elapsed)
                checksums.add(checksum)
            check(len(checksums)==1,"different results")
            run[phase].append(dict(task=task,order=order,ns=ns,checksum=checksums.pop(),seed=seed,data=h))
            save(job/"run.json",run)


def freeze(run):
    c=optimize.select(run)["challenger"]
    return dict(screen=identity(run["screen"]),engine=identity(run["engine"]),
                tool=run["tool"],cache=run["cache"],cpu=run["cpu"],compiler=run["compiler"],
                load=run["load"],budget=run["budget"],workers=run["workers"],
                flags=run["flags"],owner=run["owner"],steps=run["proof_order"],
                pair={k:run["attempts"][k] for k in ("incumbent",c)})


def experiment(project,job,plans,workers,numeric,budget,exhaustive,load):
    check(platform.system()=="Darwin" and platform.machine()=="arm64","requires Apple Silicon")
    preflight(load)
    check(budget>0,"invalid budget")
    job.mkdir(parents=True)
    start=time.monotonic()
    deadline=start+budget
    m=setup(project,plans,workers,numeric)
    cc=shutil.which(os.environ.get("CC","clang"))
    check(cc,"missing compiler")
    info=subprocess.check_output([cc,"-###","-mcpu=native","-x","c","-c","/dev/null"],
                                 text=True,stderr=subprocess.STDOUT)
    cpu=re.search(r'"-target-cpu" "([^"]+)"',info)
    check(cpu,"unknown CPU")
    run=dict(**configuration(m,plans,workers,numeric),load=load,budget=budget,cpu=cpu[1],
             compiler=subprocess.check_output([cc,"--version"],text=True).splitlines()[0],
             host=platform.platform(),python=platform.python_version(),exhaustive=exhaustive,
             started=time.strftime("%FT%TZ",time.gmtime()),attempts={},screen=[],confirmation=[],proof_order=[])
    try:
        for name,q in m.pool.items():
            entry=dict(tested=False,verified=False,plan=q.lean())
            run["attempts"][name]=entry
            d=job/name
            data=inputs(m,q)
            write(d/"input",data)
            entry["inputs"]=amounts(data)
            entry["tested"]=agent.build(d,cc,m.flags,deadline)
            entry["test_log"]=digest(d/"test.log")
            if entry["tested"]:
                entry["artifact"]=digest(d/"test")
            else:
                entry["failure"]="native or sanitizer test failed"
            optimize.validate(run,job,name)
            save(job/"run.json",run)
        tested=[k for k in m.pool if run["attempts"][k]["tested"]]
        check("incumbent" in tested,"incumbent failed tests")
        compare(run,job,"screen",tested,deadline)
        cost=time.monotonic()
        with Session(not numeric) as session:
            run.update(cache=session.events,tool=session.tool,library=session.key)
            for name in schedule(run,exhaustive):
                d=job/name
                optimize.validate(run,job,name)
                entry=run["attempts"][name]
                run["proof_order"].append(name)
                begin=time.monotonic()
                try:
                    proof=session.verify(d,m,m.pool[name],deadline)
                except (ValueError,OSError,subprocess.SubprocessError):
                    entry.update(proof_seconds=time.monotonic()-begin,failure="interrupted proof")
                    if (d/"proof.log").exists():
                        entry["proof_log"]=digest(d/"proof.log")
                    raise
                expected,cert=verify_recipe(inputs(m,m.pool[name]))
                check(files(d/"input")==expected and cert==proof["certificate"],"changed certificate")
                entry.update(inputs=expected,certificate=cert,owner_key=proof["owner"])
                agent.bind_proof(d,entry,proof)
                optimize.validate(run,job,name)
                print(name,entry.get("failure","proved"),proof["seconds"],flush=True)
                save(job/"run.json",run)
        run["verification_s"]=round(time.monotonic()-cost,6)
        check_order(run)
        challenger=optimize.select(run)["challenger"]
        if challenger:
            pair=["incumbent",challenger]
            run["frozen"]={k:run["attempts"][k]["artifact"] for k in pair}
            save(job/"freeze.json",freeze(run))
            print("frozen",challenger,flush=True)
            compare(run,job,"confirmation",pair,deadline)
        for name in m.pool:
            optimize.validate(run,job,name)
        check(engine()==run["engine"] and time.monotonic()<=deadline,"engine changed or over budget")
        run["result"]=result(run)
    except (ValueError,OSError,subprocess.SubprocessError) as error:
        run["result"]=dict(decision="KEEP",reason=str(error),incomplete=True)
        raise
    finally:
        run["elapsed"]=round(time.monotonic()-start,6)
        save(job/"run.json",run)
        (job/"run.sha256").write_text(digest(job/"run.json")+"\n")
    return run


def pack(job,out,run):
    out.mkdir(parents=True)
    for file in ("run.json","run.sha256","freeze.json"):
        if (job/file).exists():
            shutil.copyfile(job/file,out/file)
    for name in run["order"]:
        (out/name).mkdir()
        for file in ("input/kernel.h","input/Certificate.lean","test.log","proof.log","proof/verified"):
            path=job/name/file
            if path.is_file():
                shutil.copyfile(path,out/name/path.name)


def replay(project,job,reprove=False):
    run=json.loads((job/"run.json").read_text())
    check((job/"run.sha256").read_text()==digest(job/"run.json")+"\n","changed archive")
    check(not run["result"].get("incomplete") and 0<run["elapsed"]<=run["budget"],"incomplete experiment")
    plans,workers,numeric=run["plans"],run["workers"],run["numeric"]
    m=setup(project,plans,workers,numeric)
    check(all(run[k]==v for k,v in configuration(m,plans,workers,numeric).items()),
          "changed owner, engine or policy")
    check_order(run)
    shared,owner=run["cache"]
    req=NUMERIC+("" if numeric else graph_requirements())
    core=identity([run["tool"],agent.sha(library(not numeric)),req,digest(HERE/"verify.py")])
    initial=inputs(m,m.pool["incumbent"])
    pre={k:initial[k] for k in ("Goal.lean","scalar.h","Initial.lean")}
    pre["Import.lean"]=b"import GraphLibrary\n"
    check(core==run["library"]==shared["key"] and
          owner["key"]==identity([core,shared["object"],m.flags,amounts(pre)]),"wrong cache key")
    check(result(run)==run["result"],"different result")
    if "frozen" in run:
        check(json.loads((job/"freeze.json").read_text())==freeze(run),"different frozen pair")
    live=(job/"incumbent/input").is_dir()
    with tempfile.TemporaryDirectory() as t:
        work=Path(t)
        for name,q in m.pool.items():
            entry=run["attempts"][name]
            d=job/name
            data=inputs(m,q)
            expected=amounts(data)
            if name in run["proof_order"]:
                expected,cert=verify_recipe(data)
                check(entry["certificate"]==cert and entry["owner_key"]==run["cache"][-1]["key"],
                      "wrong certificate or owner")
            check(entry["inputs"]==expected and entry["plan"]==q.lean(),"changed source or plan")
            check(entry.get("proof_seconds",0)>=0 and
                  (name not in run["proof_order"] or entry["proof_seconds"]>0) and
                  entry["tested"]==("artifact" in entry) and
                  ("proof_log" in entry)==(name in run["proof_order"]),"missing evidence")
            if live:
                optimize.validate(run,job,name)
            else:
                for file in ("kernel.h","Certificate.lean"):
                    check(digest(d/file)==expected[file],"changed proposal")
            for file,key in (("test.log","test_log"),("proof.log","proof_log")):
                check((d/file).exists()==(key in entry),"missing or extra log")
                if key in entry:
                    check(digest(d/file)==entry[key],"changed log")
            receipt=d/("proof/verified" if live else "verified")
            check(receipt.exists()==entry["verified"],"receipt mismatch")
            if entry["verified"]:
                check(digest(receipt)==entry["receipt"] and entry["snapshot"]==
                      {k:v for k,v in expected.items() if k!="run.clean"},"stale receipt")
            if reprove:
                root=work/name
                if name in run["proof_order"]:
                    cold(root,data,not numeric)
                    proof=prove.verify(root,time.monotonic()+120)
                    check(proof["ok"]==entry["verified"],"different independent proof result")
                else:
                    write(root/"input",data)
                check(agent.build(root,os.getenv("CC","clang"),m.flags,time.monotonic()+120)==entry["tested"],
                      "changed native or sanitizer outcome")
        seen=set()
        for row in run["screen"]+run["confirmation"]:
            check(row["data"] not in seen, "reused input")
            seen.add(row["data"])
        if reprove:
            for phase in ("screen","confirmation"):
                for row in run[phase]:
                    n=run["policy"]["sizes"][row["task"]]
                    raw=agent.generate(work/"incumbent/input",phase,row["task"],n,row["seed"],time.monotonic()+10)
                    check(agent.sha(raw)==row["data"],"changed sample")
                    for key in row["order"]:
                        val=subprocess.check_output(["./test",str(n)],cwd=work/key,input=raw,timeout=20)
                        check(val.decode().split()[1]==row["checksum"],"changed timed output")
    return run


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("project",type=Path)
    cli.add_argument("--plan",action="append",default=[])
    cli.add_argument("--workers",type=int,choices=[1,2],default=2)
    cli.add_argument("--numeric",action="store_true",help="use the original numerical schedules")
    cli.add_argument("--exhaustive",action="store_true")
    cli.add_argument("--budget",type=int,default=180)
    cli.add_argument("--out",type=Path)
    cli.add_argument("--pack",type=Path)
    cli.add_argument("--replay",type=Path)
    cli.add_argument("--reprove",action="store_true")
    cli.add_argument("--frozen",action="store_true")
    cli.add_argument("--load",type=Path,help="reviewed three-sample CPU preflight")
    cli.add_argument("--diagnostic",action="store_true",help="skip preflight and force KEEP")
    args=cli.parse_args()
    if args.frozen:
        frozen()
    if args.replay:
        check(not any((args.plan,args.out,args.diagnostic,args.exhaustive,args.numeric,args.load)),
              "replay cannot change policy")
        job=args.replay.resolve()
        run=replay(args.project,job,args.reprove)
    else:
        check(args.out and not args.reprove and not (args.load and args.diagnostic),"need --out and one preflight")
        job=args.out.resolve()
        load=("diagnostic\n" if args.diagnostic else args.load.read_text() if args.load
              else subprocess.check_output(["top","-l","3","-s","1","-n","0"],text=True))
        run=experiment(args.project,job,args.plan,args.workers,args.numeric,args.budget,args.exhaustive,load)
    if args.pack:
        check((job/"incumbent/input").is_dir(),"need live sources")
        pack(job,args.pack,run)
    print(json.dumps(run["result"],indent=2))


if __name__=="__main__":
    main()
