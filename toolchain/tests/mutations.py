"""Black-box verification and replay checks for M11 in isolated copies.

Each rejection changes a single source, profile, proof or archived artifact.
A rejection demonstrates that a change did not pass the CLI checks. It does
not by itself prove that the edited program violates its specification.
The edited native programs are never linked or executed here.
"""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
PROJECT = Path("projects/table")
BUNDLE = Path("evidence/map")
CMAP = "runtime/cmap.c"
UNIT = "projects/table/unit.c"

# Replacements must match exactly once. Some edits would still compile, and
# cosmetic edits check whether the profile actually pins the relevant bytes.
EDITS = [
    ("wrong_route", CMAP, "key % map->count", "(key + 1) % map->count"),
    ("wrong_mutex", CMAP, "*lock = &map->shards[i].lock;", "*lock = &map->shards[0].lock;"),
    ("wrong_table", CMAP, "return &map->shards[i];", "return &map->shards[0];"),
    ("global_control", CMAP, "#ifdef CM_GLOBAL_LOCK", "#if 1"),
    ("read_without_lock", CMAP, "checked(pthread_mutex_lock(lock));\n    const bool ok = table_get",
     "const bool ok = table_get"),
    ("early_write_unlock", CMAP, "const bool ok = table_put(&shard->table, key, value);\n"
     "    checked(pthread_mutex_unlock(lock));", "checked(pthread_mutex_unlock(lock));\n"
     "    const bool ok = table_put(&shard->table, key, value);"),
    ("missing_read_unlock", CMAP, "key, out);\n    checked(pthread_mutex_unlock(lock));", "key, out);"),
    ("ignored_mutex_error", CMAP, "if (status != 0)", "if (status == -1)"),
    ("skipped_table_destroy", CMAP, "if (!table_destroy(&shard->table))", "if (0)"),
    ("skipped_mutex_destroy", CMAP, "checked(pthread_mutex_destroy(&shard->lock));", "(void)shard;"),
    ("zero_width_allowed", CMAP, "shards == 0 || ", ""),
    ("wrong_width_bound", CMAP, "shards > 256", "shards > 512"),
    ("short_allocation", CMAP, "shards * sizeof(Shard)", "(shards - 1) * sizeof(Shard)"),
    ("missing_initialization", CMAP, "map->shards[i].table = (Table){0};", ""),
    ("ignore_init_failure", CMAP, "pthread_mutex_init(&map->shards[i].lock, NULL) != 0",
     "pthread_mutex_init(&map->shards[i].lock, NULL) < 0"),
    ("rollback_misses_first", CMAP, "while (i != 0)", "while (i > 1)"),
    ("rollback_leak", CMAP, "free(map);\n            return NULL;", "return NULL;"),
    ("wrapper_abi", "cmap.h", "size_t *out);", "size_t out);"),
    ("table_abi", "table.h", "size_t used;", "unsigned used;"),
    ("table_label", UNIT, "contract Table.put;", "contract Table.change;"),
    ("table_type", UNIT, "size_t *out)", "size_t out)"),
    ("wrong_update", UNIT, "t->values[i] = v;\n            return true;",
     "t->values[i] = k;\n            return true;"),
    ("wrong_lookup", UNIT, "out[0] = t->values[i];", "out[0] = t->keys[i];"),
    ("lost_rollback", UNIT, "cl_free(p);", "(void)p;"),
    ("changed_contract", "projects/table/Spec.lean", "else t = a ∧ Missing a.p_t a.p_k",
     "else t = a"),
    ("altered_contract_lock", "projects/table/contract.lock", '"Table.put"', '"Table.other"'),
    ("changed_proof", "projects/table/Proof.lean", "theorem slot_lt", "-- edit\ntheorem slot_lt"),
    ("unlocked_model", "core/History.lean", "(free : Free n s (index n op))", "(free : True)"),
    ("misrouted_model", "core/History.lean", ":= op.key % n", ":= (op.key + 1) % n"),
    ("wrong_reply_model", "core/Shard.lean", "(.get false old) m", "(.get false 0) m"),
    ("changed_linearization", "core/Linear.lean", "theorem linearizable", "-- edit\ntheorem linearizable"),
    ("changed_lifetime", "core/Lifetime.lean", "n ≤ 256 ∧ (n &&& (n - 1)) = 0\n",
     "n ≤ 512 ∧ (n &&& (n - 1)) = 0\n"),
    ("changed_progress", "core/Progress.lean", "| .waiting _ => 4", "| .waiting _ => 3"),
]


def write(path,data):
    path.chmod(0o600)
    path.write_bytes(data if isinstance(data,bytes) else data.encode())


def edit(path,old,new):
    s=path.read_text()
    if s.count(old)!=1 or old==new:
        raise ValueError(f"stale fixture in {path}: {old!r}")
    write(path,s.replace(old,new))


def copy_verifier(dst):
    dst.mkdir()
    for p in ROOT.iterdir():
        if p.is_file() and (p.suffix in (".py",".json",".h") or p.name=="lean-toolchain"):
            shutil.copyfile(p,dst/p.name)
    for rel in ("core","runtime",PROJECT):
        shutil.copytree(ROOT/rel,dst/rel,ignore=shutil.ignore_patterns("__pycache__"))


def invoke(root,mode,success):
    dst=BUNDLE if mode=="replay" else Path("new")
    cmd=[sys.executable,"-B","mutex.py",mode,str(PROJECT),"--out",str(dst)]
    p=subprocess.run(cmd,cwd=root,capture_output=True,text=True,timeout=180)
    if success:
        ok=p.returncode==0 and p.stdout.startswith(mode+" OK")
    else:
        ok=(p.returncode==1 and p.stderr.startswith("REJECTED ") and not p.stdout
            and (mode=="replay" or not (root/dst).exists()))
        failures=("timeout","timed out","maximum recursion depth","maximum number of heartbeats",
                  "stack overflow","out of memory","cannot allocate memory","sigkill",
                  "resource temporarily unavailable","traceback (most recent call last)")
        if any(term in p.stderr.lower() for term in failures):
            ok=False
    if not ok:
        raise RuntimeError(f"{root.name} {mode}: exit {p.returncode}\n{p.stdout[:400]}\n{p.stderr[:1200]}")


def files(path):
    return {str(p.relative_to(path)):p.read_bytes() for p in path.rglob("*") if p.is_file()}


def fixtures(tmp,base):
    jobs=[]
    def new(label,mode="verify"):
        case=shutil.copytree(base,tmp/label)
        if mode=="replay":
            shutil.copytree(ROOT/BUNDLE,case/BUNDLE)
        jobs.append((label,case,mode))
        return case
    for label,rel,old,replacement in EDITS:
        edit(new(label)/rel,old,replacement)
    for name,rel,append in [
        ("wrapper_revision",CMAP,b"\n/* different wrapper revision */\n"),
        ("table_reformat",UNIT,b"\n"),
        ("allocator_revision","runtime/allocator.c",b"\n/* allocator edit */\n")]:
        path=new(name)/rel
        write(path,path.read_bytes()+append)
    profile=json.loads((base/"mutex.json").read_bytes())
    if not isinstance(profile,dict) or not profile or "extra" in profile:
        raise ValueError("stale profile fixture")
    for key in sorted(profile):
        tag="profile_"+key
        if not tag.replace("_","").replace("-","").isalnum():
            raise ValueError("unexpected profile key")
        altered={**profile,key:None if profile[key] is not None else False}
        write(new(tag)/"mutex.json",json.dumps(altered)+"\n")
    write(new("profile_extra_field")/"mutex.json",json.dumps({**profile,"extra":True})+"\n")
    write(new("malformed_profile")/"mutex.json",'{"schema":')
    for name in ("receipt.json","Checked.lean","cmap.o","unit.o","allocator.o","cmap.c","ir.json"):
        path=new("tampered_"+name,"replay")/BUNDLE/name
        if name.endswith(".o"):
            data=bytearray(path.read_bytes())
            data[len(data)//2]^=1
            write(path,bytes(data))
        elif name.endswith(".json"):
            write(path,json.dumps({**json.loads(path.read_bytes()),"changed":True})+"\n")
        elif name=="cmap.c":
            edit(path,"key % map->count","(key+1) % map->count")
        else:
            write(path,path.read_bytes()+b"\n-- changed after checking\n")
    return jobs


def run(tmp):
    base=tmp/"source"
    copy_verifier(base)
    jobs=fixtures(tmp,base)
    with ThreadPoolExecutor(max_workers=3) as pool:
        controls=[]
        for mode in ("verify","replay"):
            case=shutil.copytree(base,tmp/mode)
            if mode=="replay":
                shutil.copytree(ROOT/BUNDLE,case/BUNDLE)
            controls.append(pool.submit(invoke,case,mode,True))
        for future in controls:
            future.result()
        if files(tmp/"verify/new")!=files(ROOT/BUNDLE):
            raise ValueError("clean verification produced a different bundle")
        failures=[pool.submit(invoke,case,mode,False) for _,case,mode in jobs]
        for future in failures:
            future.result()
    return dict(status="pass",accepted=["verify_original","replay_original"],
                rejected=[label for label,_,_ in jobs])


if __name__=="__main__":
    with TemporaryDirectory() as directory:
        print(json.dumps(run(Path(directory)),sort_keys=True,separators=(",",":")))
