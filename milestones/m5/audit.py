"""Files that define the authority, allowed candidate contents and evidence protocol."""
import json
from pathlib import Path

from validator import ROOT, FILES, FLAGS, GFLAGS, encode, sha, fingerprint, require
from bench import measure


def digest(x):
    return sha(encode(x))


def get(p):
    b=p.read_bytes()
    record=json.loads(b)
    require(encode(record)==b, "binding", f"noncanonical or repeated keys in {p}")
    return record


def lock_inputs():
    paths = ["audit.py","validator.py","frontend.py","m5.py","review.py","generator.py","policy.json",
             "lean-toolchain","challenge.lean.in","baseline/ring.c","src/ring.h","src/allocator.c",
             "tests/native.c","tests/libc.c","bench/timing.c","bench/measure.py"]
    paths.extend("lean/"+f for f in FILES)
    return {"schema":1,"files":{f:fingerprint(ROOT/f) for f in paths},"cflags":FLAGS,
            "testflags":GFLAGS,"timingflags":measure.FLAGS}


def check_lock():
    frozen=get(ROOT/"authority.json")
    require(frozen==lock_inputs(),"authority","authority changed or lock is stale")
    return digest(frozen)


def submission(folder):
    paths=list(folder.iterdir())
    require(len(paths)==1 and paths[0].name=="ring.c" and not paths[0].is_symlink()
            and paths[0].is_file() and paths[0].stat().st_nlink==1,
            "authority","only a single regular ring.c is admissible")
    # Snapshot once. The checker never imports or executes submission files.
    return paths[0].read_bytes()


def proof_key(frozen,tools,source,challenge):
    return digest([frozen,tools,sha(source),sha(challenge.encode())])


def code_key(source,tools):
    return digest([sha(source),FLAGS,tools["clang"],fingerprint(ROOT/"src/ring.h")])


def decision(analysis, text_bytes, policy):
    p=policy["promotion"]
    diag=analysis["diagnostics"]
    fail=[]
    if analysis["lower"]<=p["lower_must_exceed"]:
        fail.append("speedup lower bound")
    if analysis["worst_upper"]>p["critical_upper_limit"]:
        fail.append("worst slowdown upper bound")
    if text_bytes>p["max_text_bytes"]:
        fail.append("code size")
    if max(diag["half_drift"],diag["order_drift"])>p["max_drift"]:
        fail.append("timing drift")
    if diag["lag1_abs"]>p["max_abs_lag1"]:
        fail.append("serial correlation")
    if diag["batches_under_10ms"]>p["max_short_batches"]:
        fail.append("short batches")
    return {"status":"retain" if fail else "local_pass","reasons":fail}


def choose(rows):
    eligible=[r for r in rows if r["status"]=="screened"]
    require(eligible,"search","no eligible candidate")
    return max(eligible,key=lambda r:(r["analysis"]["score"],-r["build"]["text_bytes"],-r["index"]))


def validate_pair(raw,left,right,policy,seed,confirm):
    require(raw["binary_sha256"]=={"left":left["runner"],"right":right["runner"]},
            "binding","measurements do not match the rebuilt executables")
    require(tuple(policy["cases"])==measure.CASES,"authority","case mismatch")
    return measure.analyze(raw,policy["weights"],confirm,seed)


class Channel:
    """Write-once event log or strict deterministic replay of an existing log."""
    def __init__(self,path,replay=False):
        self.path=Path(path).resolve()
        self.replay=replay
        self.seen=set()
        if not replay:
            self.path.mkdir(parents=True,exist_ok=False)

    def emit(self,rel,payload):
        require(rel not in self.seen,"log","duplicate entry")
        self.seen.add(rel)
        b=payload if isinstance(payload,bytes) else encode(payload)
        f=self.path/rel
        if self.replay:
            require(f.read_bytes()==b,"binding",f"reconstructed {rel} differs from evidence")
        else:
            f.parent.mkdir(exist_ok=True,parents=True)
            with f.open("xb") as w:
                w.write(b)
            f.chmod(0o444)
        return sha(b)

    def pair(self,rel,d0,d1,seed,confirm,baseline,other,policy):
        raw=get(self.path/rel) if self.replay else measure.collect(d0/"runner",d1/"runner",seed,confirm)
        self.emit(rel,raw)
        return raw["sha256"],validate_pair(raw,baseline,other,policy,seed,confirm)

    def closed(self):
        actual={p.relative_to(self.path).as_posix() for p in self.path.rglob("*") if p.is_file()}
        require(actual==self.seen,"log",f"unexpected evidence entries {actual^self.seen}")
