#!/usr/bin/env python3
"""Proof-guided optimization of a scalar byte scan on Apple Silicon.

Use only reviewed local projects. Lean metaprograms, C and evaluator Python
execute as the user. The agent proper is synth.py and receives only the graph.
"""
import argparse
import hashlib
import json
import os
import platform
import random
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import ir
import prove
import synth
from prove import HERE, ROOT, check, digest, save

sys.path.insert(0, str(HERE.parent))
import optimize
from optimize import BASE, files, validate

PROJECT = ("Goal.lean", "scalar.h", "oracle.h", "suite.json", "data.py")
TARGET = "apple-silicon"


def machine():
    names = sorted(p.name for p in HERE.iterdir() if p.suffix in (".py", ".lean", ".c"))
    return {f: digest(HERE/f) for f in [*names, "../optimize.py"]}


def frozen():
    manifest = (HERE/"frozen.sha256").read_text().splitlines()
    check(machine() == {f:h for h,f in (line.split() for line in manifest)},
          "different optimizer or policy")


def capture(project):
    owner = {f: (project/f).read_bytes() for f in PROJECT}
    owner.update({"test.c": (HERE/"test.c").read_bytes(),
                  "Library.lean": prove.library().encode()})
    return owner


def sha(data):
    return hashlib.sha256(data).hexdigest()


def policy(owner):
    tasks = json.loads(owner["suite.json"])
    check(isinstance(tasks, dict) and tasks and
          all(re.fullmatch("[a-z0-9_-]+", t) and type(n) is int and 0 < n <= 2**26
              for t,n in tasks.items()), "invalid suite")
    return dict(tasks=list(tasks), sizes=tasks, screen=6, pairs=12,
                min_wins=0.70, min_speedup=1.02)


def flags(a):
    return [*optimize.FLAGS, "-Wno-unused-parameter", "-mcpu=native",
            "-DOUTPUTS="+str(sum(len(b.sinks) for b in a))]


SAN = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]


def build(root, cc, options, deadline):
    with (root/"test.log").open("x") as log:
        for name, extra in [("test", []), ("sanitized", SAN)]:
            cmd = [cc,*options,*extra,"test.c","-o","../"+name]
            for args, cwd in [(cmd, root/"input"), (["./"+name],root)]:
                if subprocess.run(args, cwd=cwd, stdout=log, stderr=subprocess.STDOUT,
                                  timeout=deadline-time.monotonic()).returncode:
                    return False
    return True


def generate(folder, phase, task, size, seed, deadline):
    cmd = [sys.executable, "-I", "data.py", phase, task, str(size), str(seed)]
    data = subprocess.check_output(cmd, cwd=folder, timeout=deadline-time.monotonic())
    check(len(data) == size, "evaluator generated wrong length")
    return data


def bind_proof(root, a, proof):
    a.update(proof_seconds=proof["seconds"], proof_log=proof["log"],
             counter=proof["counter"], verified=proof["ok"])
    if proof["ok"]:
        a.update(snapshot=files(root/"proof/source"), receipt=digest(root/"proof/verified"))
    else:
        a.update(failure="proof rejected")


def experiment(args, job):
    start = time.monotonic()
    deadline = start + args.budget
    check(platform.system() == "Darwin" and platform.machine() == "arm64", "requires Apple Silicon")
    owner = capture(args.project)
    reach, a = ir.parse_scalar(owner["scalar.h"].decode())
    other = [p.read_bytes() for p in args.candidate]
    cc = shutil.which(os.environ.get("CC", "clang"))
    check(cc, "compiler required")
    lean = os.environ.get("LEAN","lean")
    tool = Path(os.getenv("CLEAN", ROOT/"build/clean")).resolve()

    def version(*cmd):
        return subprocess.check_output(cmd, text=True).splitlines()[0]

    details = subprocess.check_output([cc,"-###","-mcpu=native","-x","c","-c","/dev/null"],
                                      text=True,stderr=subprocess.STDOUT)
    cpu = re.search(r'"-target-cpu" "([^"]+)"', details)
    check(cpu, "cannot identify target CPU")
    run = dict(target=args.target, cpu=cpu[1], started_utc=time.strftime("%FT%TZ",time.gmtime()),
               host=platform.platform(), compiler=version(cc,"--version"), cc=cc,
               lean=version(lean,"--version"), flags=flags(a), sanitizer=SAN,
               verifier=digest(tool), machine=machine(), python=platform.python_version(),
               owner={f:sha(v) for f,v in owner.items()}, policy=policy(owner),
               budget_s=args.budget, order=[], attempts={}, screen=[], confirmation=[])
    (job/"owner").mkdir()
    for f,v in owner.items():
        (job/"owner"/f).write_bytes(v)

    def record():
        run["elapsed_s"] = round(time.monotonic()-start, 4)
        save(job/"run.json",run)

    def check_owner():
        check(files(job/"owner") == run["owner"] and machine() == run["machine"]
              and digest(tool) == run["verifier"], "changed evaluator or verifier")
        if "frozen" in run:
            check(json.loads((job/"freeze.json").read_text()) == run["frozen"],"stale freeze")

    def prepare(name, b, edits, external=None):
        src = prove.prepare(job/name, owner, a, b, edits, reach)
        if external is not None:
            (src/"kernel.h").write_bytes(external)
            prove.recipe(src)
        run["order"].append(name)
        entry = dict(tested=False, verified=False, inputs=files(src), edits=len(edits),
                     passes=len(b) if external is None else None)
        run["attempts"][name] = entry
        record()
        return entry

    seeds = set()

    def measure(phase, group, rounds):
        check_owner()
        cycle = group.copy()
        for j in range(rounds):
            if j % len(group) == 0:
                random.SystemRandom().shuffle(cycle)
            for task in run["policy"]["tasks"]:
                k = j % len(group)
                order = cycle[k:]+cycle[:k]
                seed = secrets.randbits(64)
                while seed in seeds:
                    seed = secrets.randbits(64)
                seeds.add(seed)
                n = run["policy"]["sizes"][task]
                data = generate(job/"owner", phase, task, n, seed, deadline)
                times, results = {}, set()
                for c in order:
                    validate(run,job,c)
                    sample = subprocess.check_output(["./test",str(n)], input=data, cwd=job/c,
                                                     timeout=deadline-time.monotonic())
                    ns, result = sample.decode().split()
                    times[c] = int(ns)
                    results.add(result)
                    validate(run,job,c)
                check(len(results)==1, "timed outputs disagree")
                run[phase].append(dict(task=task,seed=seed,order=order,ns=times,
                                       checksum=results.pop(), data=sha(data)))
                record()

    try:
        # The first inexpensive hypothesis is speculative. Verify its edits
        # before committing to its code. A failed table supplies the next
        # search domain. Reuse the successful probe only after native tests.
        examples = []
        while True:
            proposals = synth.propose(a,examples)
            _, b, edits = proposals[0]
            if examples or not any(e[0]=="unary" for e in edits):
                break
            name = "probe"
            root = job/name
            entry = prepare(name,b,edits)
            proof = prove.verify(root,deadline)
            if proof["ok"]:
                # Exactly this proposal is reused in the main pool below.
                root.rename(job/"synthesized")
                run["order"].pop()
                run["attempts"].pop(name)
                break
            bind_proof(root,entry,proof)
            validate(run,job,name)
            record()
            if not proof["counter"]:
                raise ValueError("unexplained rejection in synthesis")
            examples.append(proof["counter"][1])
            print("Lean refuted",proof["counter"],"retrying with all 256 values",flush=True)

        run["feedback"] = examples
        prepare(BASE,a,[])
        for name,b,edits in proposals:
            if (job/name).exists():
                check(name=="synthesized" and proof["ok"], "unexpected reused proposal")
                run["order"].append(name)
                run["attempts"][name] = entry
                bind_proof(job/name,entry,proof)
            else:
                prepare(name,b,edits)
        for i,header in enumerate(other):
            # Unrestricted, test-only controls get the same flags and timings.
            # A different source without a matching witness fails round trip.
            prepare("control"+str(i),a,[],header)
        group = []
        for name in run["order"]:
            if name == "probe":
                continue
            d, attempt = job/name, run["attempts"][name]
            attempt["tested"] = build(d,cc,run["flags"],deadline)
            attempt["test_log"] = digest(d/"test.log")
            if attempt["tested"]:
                attempt["artifact"] = digest(d/"test")
                group.append(name)
            else:
                attempt["failure"] = "build, differential or sanitizer failure"
            validate(run,job,name)
            record()
        check(BASE in group,"scalar reference failed native tests")
        measure("screen",group,run["policy"]["screen"])
        for name in group:
            attempt = run["attempts"][name]
            if not attempt["verified"]:
                bind_proof(job/name,attempt,prove.verify(job/name,deadline))
                validate(run,job,name)
                record()
            print(name,attempt.get("failure","proved"),attempt["proof_seconds"],"s",flush=True)
        chosen = optimize.select(run)["challenger"]
        if chosen:
            pair = [BASE,chosen]
            run["frozen"] = {c:run["attempts"][c]["artifact"] for c in pair}
            save(job/"freeze.json",run["frozen"])
            record()
            print("frozen",chosen,flush=True)
            measure("confirmation",pair,run["policy"]["pairs"])
        check_owner()
        for name in run["order"]:
            validate(run,job,name)
        check(time.monotonic() <= deadline, "budget exhausted")
        run["result"] = optimize.decide(run)
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        run["result"] = dict(decision="KEEP",reason=str(error),incomplete=True)
        raise
    finally:
        record()
        (job/"run.sha256").write_text(digest(job/"run.json")+"\n")
    return run


def read_run(job):
    check(digest(job/"run.json") == (job/"run.sha256").read_text().strip(), "changed run")
    run = json.loads((job/"run.json").read_text())
    check(not run["result"].get("incomplete"), "incomplete experiment")
    check(run["machine"] == machine(), "optimizer changed since evaluation")
    check(run["result"] == optimize.decide(run), "different promotion decision")
    if "frozen" in run:
        check(json.loads((job/"freeze.json").read_text()) == run["frozen"], "stale freeze")
    return run


def pack(job, dest, run):
    """Preserve raw rows, source, proofs and logs without executables or .oleans."""
    dest.mkdir(parents=True)
    for f in ["run.json","run.sha256","freeze.json"]:
        if (job/f).is_file():
            shutil.copyfile(job/f,dest/f)
    for name in run["order"]:
        src, out = job/name,dest/name
        out.mkdir()
        for f in ["input/kernel.h","input/Proposal.lean","test.log","proof.log","proof/verified"]:
            if (src/f).is_file():
                shutil.copyfile(src/f,out/Path(f).name)


def replay(project, job, reprove=False):
    # A pack omits shared project inputs. Reconstruct them with the supplied
    # project and the frozen machine, and regenerate every proposed graph.
    run = read_run(job)
    live = (job/"owner").exists()
    owner = capture(project)
    check({f:sha(v) for f,v in owner.items()} == run["owner"], "different owner inputs")
    check(not live or files(job/"owner")==run["owner"],"changed evaluator")
    reach,a = ir.parse_scalar(owner["scalar.h"].decode())
    check(run["policy"]==policy(owner) and run["flags"]==flags(a)
          and run["target"]==TARGET and run["sanitizer"]==SAN,"changed evaluation")
    deadline = time.monotonic()+600
    generated = {}
    attempts = run["attempts"]
    if "probe" in attempts:
        _,b,edits = synth.propose(a,[])[0]
        generated["probe"] = (b,edits)
        counter = attempts["probe"]["counter"]
        check(counter is not None and [counter[1]] == run["feedback"], "missing proof feedback")
    else:
        check(run["feedback"]==[], "unexplained feedback")
    generated[BASE] = (a,[])
    for name,b,edits in synth.propose(a,run["feedback"]):
        generated[name] = (b,edits)
    for i in range(len(attempts)-len(generated)):
        generated["control"+str(i)] = (a,[])
    check(list(generated)==run["order"], "different search path")

    with tempfile.TemporaryDirectory() as tmp:
        for name,(b,edits) in generated.items():
            entry = attempts[name]
            path = job/name
            if live:
                validate(run,job,name)
            d = Path(tmp)/name
            src = prove.prepare(d,owner,a,b,edits,reach)
            saved = path/"input" if live else path
            if name.startswith("control"):
                shutil.copyfile(saved/"kernel.h",src/"kernel.h")
                prove.recipe(src)
            for f in ["kernel.h","Proposal.lean"]:
                check(digest(saved/f)==digest(src/f), "changed C or witness for "+name)
            check(files(src)==entry["inputs"] and entry["edits"]==len(edits), "stale proposal")
            for k,f in [("proof_log","proof.log"),("test_log","test.log")]:
                if k in entry:
                    check(digest(path/f)==entry[k], "changed log for "+name)
            receipt = path/"proof/verified" if live else path/"verified"
            check(receipt.exists() == entry["verified"], "missing or unexpected receipt")
            if entry["verified"]:
                check(entry["tested"] and digest(receipt)==entry["receipt"]
                      and entry["snapshot"]=={k:v for k,v in files(src).items() if k!="run.clean"},
                      "different verified sources")
            if reprove and "proof_log" in entry:
                pr = prove.verify(d,deadline)
                check(pr["ok"] == entry["verified"] and pr["counter"]==entry["counter"],
                      "proof outcome changed for "+name)
                print("reproduced",name,"accept" if pr["ok"] else "reject",pr["counter"],flush=True)
            if reprove and entry["tested"]:
                check(build(d,os.environ.get("CC","clang"),run["flags"],deadline),
                      "native check failed for "+name)
        for phase in ["screen","confirmation"]:
            for row in run[phase]:
                t = row["task"]
                data = generate(src,phase,t,run["policy"]["sizes"][t],row["seed"],deadline)
                check(sha(data)==row["data"], "different evaluator bytes")
                if reprove:
                    for c in row["order"]:
                        result = subprocess.check_output(["./test",str(len(data))],cwd=Path(tmp)/c,
                                                         input=data,timeout=deadline-time.monotonic())
                        check(result.decode().split()[1] == row["checksum"], "different timed output")
    return run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project",type=Path)
    parser.add_argument("--target",choices=[TARGET],default=TARGET)
    parser.add_argument("--budget",type=int,default=240,help="seconds including proofs")
    parser.add_argument("--out",type=Path,help="new evidence directory")
    parser.add_argument("--candidate",action="append",type=Path,default=[],help="extra C control")
    parser.add_argument("--replay",type=Path,help="rescore live or packed evidence")
    parser.add_argument("--reprove",action="store_true",help="repeat proofs and native checks on replay")
    parser.add_argument("--pack",type=Path,help="new archive with no binaries")
    parser.add_argument("--frozen",action="store_true",help="require the registered optimizer")
    args = parser.parse_args()
    if args.frozen:
        frozen()
    if args.replay:
        check(not args.candidate and not args.out, "replay cannot change candidates")
        job = args.replay.resolve()
        run = replay(args.project,job,args.reprove)
    else:
        check(args.budget>0 and not args.reprove,"positive budget required, --reprove needs --replay")
        if args.out:
            job = args.out.resolve()
            job.mkdir(parents=True)
        else:
            job = Path(tempfile.mkdtemp(prefix="scan-",dir=ROOT/"build"))
        print(job,flush=True)
        run = experiment(args,job)
    if args.pack:
        check((job/"owner").is_dir(),"pack needs live artifacts")
        pack(job,args.pack,run)
    print(json.dumps(run["result"],indent=2))


if __name__ == "__main__":
    main()
