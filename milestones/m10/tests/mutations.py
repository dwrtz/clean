"""M10 black-box CLI checks in disposable project, verifier and bundle copies.

The failure of an existing proof on edited C is a regression test. This
harness does not claim that every rejected source has a false specification.
None of the programs under mutation are executed here.
"""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
BUNDLE = ROOT/"evidence/clip"
PROJECT = ROOT/"projects/clip"


def invoke(cli, action, source, out, expect_ok):
    cmd = [sys.executable,"-B",str(cli),action,str(source),"--out",str(out)]
    p = subprocess.run(cmd,cwd=cli.parent,capture_output=True,text=True,timeout=165)
    if expect_ok:
        ok = p.returncode == 0 and p.stdout.startswith(action+" OK")
    else:
        ok = (p.returncode == 1 and p.stderr.startswith("REJECTED ") and not p.stdout
              and (action != "verify" or not out.exists()))
        for resource in ("timeout","timed out","maximum recursion depth","maximum number of heartbeats",
                         "stack overflow","out of memory","cannot allocate memory","sigkill",
                         "resource temporarily unavailable","traceback (most recent call last)"):
            if resource in p.stderr.lower():
                ok = False
    if not ok:
        raise RuntimeError(f"unexpected CLI result {cmd!r}, status {p.returncode}\n"
                           f"{p.stdout[:500]}\n{p.stderr[:1800]}")


def write(path,data):
    path.chmod(0o600)
    if isinstance(data,bytes):
        path.write_bytes(data)
    else:
        path.write_text(data)


def edit(path,old,new):
    text=path.read_text()
    if text.count(old)!=1 or old==new:
        raise ValueError(f"stale fixture in {path.name}: {old!r}")
    write(path,text.replace(old,new))


def verifier_copy(tmp):
    """Replaying an untouched copy first checks its dependency closure."""
    tmp.mkdir()
    for p in ROOT.iterdir():
        if p.is_file() and (p.suffix in (".py",".json",".h") or p.name=="lean-toolchain"):
            shutil.copyfile(p,tmp/p.name)
    for name in ("runtime","core"):
        shutil.copytree(ROOT/name,tmp/name,ignore=shutil.ignore_patterns("__pycache__"))
    return tmp/"fj.py"


def mutations(tmp,cli):
    jobs=[]

    def verify(name):
        d=shutil.copytree(PROJECT,tmp/name)
        jobs.append((name,(cli,"verify",d,tmp/(name+".out"),False)))
        return d

    # Single changes to the worker, including operations that still compile.
    for name,old,new in [
        ("past_slice","dst[i] = ceiling;","dst[i + 1] = ceiling;"),
        ("wrong_threshold","src[i] > ceiling","src[i] >= ceiling"),
        ("missing_count","count = count + 1;","count = count + 0;"),
        ("wrong_return","return count;","return i;"),
        ("mutable_input","const size_t *src","size_t *src"),
        ("length_scalar_swap","size_t n, size_t ceiling","size_t ceiling, size_t n"),
        ("wrong_worker_symbol","size_t clip_chunk(","size_t other_chunk("),
        ("wrong_label","contract Clip.chunk;","contract Clip.changed;"),
    ]:
        edit(verify(name)/"unit.c",old,new)
    edit(verify("changed_spec")/"Spec.lean","src i > ceiling","src i >= ceiling")
    edit(verify("forbidden_placeholder")/"Proof.lean",
         "theorem proved : Claim := by","theorem proved : Claim := by\n  sorry")
    edit(verify("wrong_proof")/"Proof.lean",
         "hits src c n ≤ n := by","hits src c n < n := by")
    edit(verify("changed_parallel_goal")/"Goal.lean","asked ≤ maxWord","asked < maxWord")
    edit(verify("forbidden_parallel_proof")/"Parallel.lean","theorem proved : Certificate := by",
         "theorem proved : Certificate := by\n  sorry")
    edit(verify("wrong_parallel_proof")/"Parallel.lean","exact combined hv hp rfl","exact combined hp hv rfl")
    edit(verify("read_output")/"unit.c","dst[i] = src[i];","dst[i] = dst[i];")
    edit(verify("multiple_stores")/"unit.c","dst[i] = ceiling;","dst[i] = ceiling; dst[i] = ceiling;")
    write(verify("altered_fork_lock")/"fork.lock","{}\n")
    lock=verify("altered_lock")/"contract.lock"
    write(lock,"{}\n")

    for name,key,value in [
        ("boolean_schema","schema",True),
        ("entry_collision","entry","clip_chunk"),
        ("manifest_worker","worker","other_chunk"),
        ("unknown_partition","partition","overlapping"),
        ("abandoned_suffix","fallback","return-early"),
        ("wrong_reduction","reduce","max"),
        ("shared_destination","access",["shared-read","shared-write","length","scalar"]),
        ("permuted_access","access",["exclusive-write","shared-read","length","scalar"]),
        ("unknown_field","optimistic",True),
        ("missing_partition","partition",None),
    ]:
        p=verify(name)/"fork.json"
        obj=json.loads(p.read_text())
        if value is None:
            del obj[key]
        else:
            obj[key]=value
        write(p,json.dumps(obj,indent=2)+"\n")
    p=verify("duplicate_key")/"fork.json"
    edit(p,"{",'{\n  "reduce": "max",')
    write(verify("malformed_json")/"fork.json",'{"schema":1,"entry":')

    # Mutate the installed launcher template independently of the project.
    for name,old,new in [
        ("overlap_launcher","job->dst = dst + base;","job->dst = dst;"),
        ("skipped_join","if (pthread_join(jobs[j].thread, NULL) != 0)","if (0)"),
        ("lost_result","total += jobs[j].result;","total = jobs[j].result;"),
    ]:
        variant=verifier_copy(tmp/name)
        edit(variant.parent/"runtime/fork.c.in",old,new)
        d=shutil.copytree(PROJECT,tmp/(name+".src"))
        jobs.append((name,(variant,"verify",d,tmp/(name+".out"),False)))

    # Each replay changes one archived artifact, preserving the source tree.
    for name in ("unit.o","launcher.c","launcher.o","Checked.lean","receipt.json","ir.json"):
        label="tampered_"+name
        d=shutil.copytree(PROJECT,tmp/(label+".src"))
        out=shutil.copytree(BUNDLE,tmp/(label+".out"))
        file=out/name
        if name.endswith(".o"):
            buf=bytearray(file.read_bytes())
            buf[len(buf)//2]^=1
            write(file,bytes(buf))
        elif name=="launcher.c":
            edit(file,"job->dst = dst + base;","job->dst = dst;")
        elif name.endswith(".json"):
            obj=json.loads(file.read_text())
            obj["unverified"]=True
            write(file,json.dumps(obj,indent=2,sort_keys=True)+"\n")
        else:
            write(file,file.read_text()+"\n-- modified after verification\n")
        jobs.append((label,(cli,"replay",d,out,False)))
    return jobs


def check_all(tmp):
    cli=verifier_copy(tmp/"original")
    project=shutil.copytree(PROJECT,tmp/"clean")
    evidence=shutil.copytree(BUNDLE,tmp/"clean.out")
    reformatted=shutil.copytree(PROJECT,tmp/"format")
    edit(reformatted/"unit.c","dst[i] = ceiling;","dst[i]=  ceiling;")
    changed=tmp/"format.out"
    with ThreadPoolExecutor(max_workers=3) as pool:
        controls=[pool.submit(invoke,cli,"replay",project,evidence,True),
                  pool.submit(invoke,cli,"verify",reformatted,changed,True)]
        for fut in controls:
            fut.result()
        for name in ("unit.o","launcher.c","launcher.o","Checked.lean"):
            if (evidence/name).read_bytes()!=(changed/name).read_bytes():
                raise RuntimeError("formatting changed "+name)
        jobs=mutations(tmp,cli)
        futures=[pool.submit(invoke,*args) for _,args in jobs]
        for fut in futures:
            fut.result()
    return dict(status="pass",accepted=["replay_original","same_contract_reformat"],
                rejected=[name for name,_ in jobs])


if __name__=="__main__":
    with TemporaryDirectory() as directory:
        print(json.dumps(check_all(Path(directory)),sort_keys=True,separators=(",",":")))
