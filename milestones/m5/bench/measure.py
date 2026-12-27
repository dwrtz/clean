"""Paired M5 screening and confirmation on prebuilt ring executables.

Unsigned records detect accidental changes. The caller must bind raw records,
binary hashes and the fixed workload to the independently recorded run.
"""
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import random
import re
import select
import statistics
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "src"
ARMS = ("left", "right")
GROUP = {"tiny_wrap": 1, "linear_1024": 1, "wrap_1024": 1, "grow_4096": 8, "append_512": 1}
CASES = tuple(GROUP)
FLAGS = ["-std=c17", "-O3", "-fno-lto", "-Wall", "-Wextra", "-Werror"]
SOURCES = (SRC/"ring.h", SRC/"allocator.c", HERE/"timing.c")
RESAMPLES = 10000


def _require(ok, msg):
    if not ok:
        raise ValueError(msg)


def _digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def _seal(payload):
    data = json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
    return hashlib.sha256(data).hexdigest()


def link(obj: Path, dest: Path) -> None:
    """Link a fixed GCC harness with the submitted object in an isolated build directory."""
    obj, dest = Path(obj), Path(dest)
    _require(obj.resolve() != dest.resolve(), "would overwrite input object")
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        for src in SOURCES:
            (d/src.name).write_bytes(src.read_bytes())
        (d/"kernel.o").write_bytes(obj.read_bytes())
        sp.run(["gcc", *FLAGS, "timing.c", "allocator.c", "kernel.o", "-o", "runner"],
               cwd=d, check=True, timeout=30)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes((d/"runner").read_bytes())
        dest.chmod(0o700)


def _config(seed, confirm):
    _require(type(seed) is int and type(confirm) is bool, "invalid seed or confirmation mode")
    return dict(schema=2, seed=seed, confirm=confirm, pairs=30 if confirm else 3,
                warmups=5 if confirm else 1, target_ns=16_000_000 if confirm else 1_500_000,
                calibration_arms=list(ARMS) if confirm else ["left"],
                group=dict(GROUP), flags=list(FLAGS),
                sources={p.name: _digest(p) for p in (*SOURCES, HERE/"measure.py")})


def _cpu(pin, affinity):
    def read(path):
        try:
            return Path(path).read_text().strip()
        except OSError:
            return None
    info = {}
    for section in Path("/proc/cpuinfo").read_text().split("\n\n"):
        fields = dict(x.strip().split(":", 1) for x in section.splitlines() if ":" in x)
        fields = {k.strip(): v.strip() for k, v in fields.items()}
        if fields.get("processor") == str(pin):
            info = fields
            break
    base = f"/sys/devices/system/cpu/cpu{pin}/"
    return dict(pin=pin, affinity=sorted(affinity), properties={k: info.get(k) for k in
                ("vendor_id", "model name", "cpu family", "model", "stepping", "microcode", "flags")},
                os=platform.system(), kernel=platform.release(), python=platform.python_version(),
                libc=list(platform.libc_ver()), arch=platform.machine(),
                governor=read(base+"cpufreq/scaling_governor"),
                smt_siblings=read(base+"topology/thread_siblings_list"),
                placement="first touch on pinned process, physical placement unknown",
                exclusive=False, gcc=sp.check_output(["gcc", "--version"], text=True).splitlines()[0])


def _schedule(config):
    """A seed deterministically fixes the order and payload of every measured point."""
    rng = random.Random(f"schedule/{config['seed']}/{config['confirm']}")
    n = config["pairs"]
    orders = {}
    for name in CASES:
        preferred = rng.randrange(2)
        seq = [ARMS[(preferred+i)%2] for i in range(n)]
        rng.shuffle(seq)
        orders[name] = seq
    for pair in range(-config["warmups"], n):
        shuffled = list(CASES)
        rng.shuffle(shuffled)
        for name in shuffled:
            first = orders[name][pair] if pair >= 0 else rng.choice(ARMS)
            yield dict(pair=pair, case=name, first=first, payload=rng.randrange(1, 2**32))


def _calibrate(config, probe):
    """Use incumbent-only screens. For confirmation, size pairs for the faster arm."""
    rng = random.Random(f"calibration/{config['seed']}/{config['confirm']}")
    threshold = 3_000_000 if config["confirm"] else 250_000
    arms = config["calibration_arms"]

    def estimate(arm, name):
        def call():
            return probe(arm, name, count, rng.randrange(1, 2**32))
        count = 1
        while call() < threshold:
            count *= 2
            _require(count <= 2**21, "invalid calibration throughput")
        dt = statistics.median([call(),call(),call()])
        reps = (config["target_ns"]*count + dt-1)//dt
        _require(1 <= reps <= 2**24, "invalid round count")
        return reps

    # Establish the allocator's steady state for the entire workload before
    # probing each stratum. Record every probe, including preconditioning.
    for _ in range(2):
        for name in CASES:
            nonce = rng.randrange(1, 2**32)
            for arm in arms:
                probe(arm, name, 8, nonce)
    return {name: max(estimate(arm, name) for arm in arms) for name in CASES}


def _measure(procs, pin, arm, name, rounds, nonce):
    p = procs[arm]
    req = [CASES.index(name), rounds, nonce]
    p.stdin.write((" ".join(map(str, req))+"\n").encode())
    p.stdin.flush()
    _require(select.select([p.stdout], [], [], 10)[0], "timing runner timed out")
    reply = p.stdout.readline(128)
    _require(reply.endswith(b"\n"), "incomplete timing response")
    fields = list(map(int, reply.split()))
    _require(len(fields)==5 and fields[1:]==[pin, *req] and 0 < fields[0] < 10**10,
             f"{arm} runner failed, migrated or returned an invalid measurement")
    return fields[0]


def collect(left: Path, right: Path, seed: int, confirm: bool) -> dict:
    """Execute trusted runners only. No partial or interrupted run returns a record."""
    cfg = _config(seed, confirm)
    paths = {"left": Path(left).resolve(), "right": Path(right).resolve()}
    hashes = {a: _digest(p) for a,p in paths.items()}
    affinity = os.sched_getaffinity(0)
    pin = max(affinity)
    cpu = _cpu(pin, affinity)
    procs, probes, rows = {}, [], []
    try:
        os.sched_setaffinity(0, {pin})
        for a,p in paths.items():
            procs[a] = sp.Popen([str(p)], cwd=p.parent, stdin=sp.PIPE, stdout=sp.PIPE)
        def probe(arm, name, count, nonce):
            dt = _measure(procs,pin,arm,name,count,nonce)
            probes.append([arm,name,count,nonce,dt])
            return dt
        rounds = _calibrate(cfg,probe)
        for row in _schedule(cfg):
            name = row["case"]
            reps = rounds[name]
            seq = ARMS if row["first"] == "left" else ARMS[::-1]
            row.update(rounds=reps, operations=reps*GROUP[name])
            for a in seq:
                row[a+"_ns"] = _measure(procs,pin,a,name,reps,row["payload"])
            rows.append(row)
        for p in procs.values():
            p.stdin.close()
            _require(p.wait(timeout=5)==0 and not p.stdout.read(1), "abnormal timing runner exit")
        _require(all(_digest(paths[a])==hashes[a] for a in ARMS), "benchmark executable changed")
    finally:
        os.sched_setaffinity(0,affinity)
        for p in procs.values():
            if p.poll() is None:
                p.kill()
                p.wait()
            p.stdin.close()
            p.stdout.close()
    raw = dict(config=cfg, binary_sha256=hashes, cpu=cpu, calibration=probes,
               rounds=rounds, rows=rows)
    raw["sha256"] = _seal(raw)
    return raw


def _validate(raw, config):
    _require(type(raw) is dict and set(raw)==
             {"config","binary_sha256","cpu","calibration","rounds","rows","sha256"},
             "invalid timing record")
    _require(raw["sha256"]==_seal({k:v for k,v in raw.items() if k!="sha256"}), "timing digest mismatch")
    _require(_seal(raw["config"])==_seal(config), "changed schedule settings, seed, or harness")
    _require(set(raw["binary_sha256"])==set(ARMS) and all(
        isinstance(v,str) and re.fullmatch(r"[a-f0-9]{64}",v)
        for v in raw["binary_sha256"].values()), "bad runner hashes")
    cpu = raw["cpu"]
    _require(type(cpu.get("pin")) is int and cpu["pin"]==max(cpu["affinity"])
             and cpu["exclusive"] is False and cpu["properties"].get("model name"),
             "invalid processor profile")
    _require(type(raw["calibration"]) is list, "invalid calibration")
    probes = iter(raw["calibration"])
    def valid(t):
        return type(t) is int and 0 < t < 10**10
    def replay(arm,name,count,nonce):
        row = next(probes,None)
        _require(type(row) is list and len(row)==5 and _seal(row[:4])==_seal([arm,name,count,nonce])
                 and valid(row[4]),"invalid calibration trace")
        return row[4]
    rounds = _calibrate(config,replay)
    _require(not list(probes) and _seal(rounds)==_seal(raw["rounds"]), "batch size mismatch")
    samples = {k:[] for k in CASES}
    order = {k:[] for k in CASES}
    rows = raw["rows"]
    _require(type(rows) is list and len(rows)==(config["warmups"]+config["pairs"])*len(CASES),
             "wrong count of measured or warmup rows")
    for row, expected in zip(rows,_schedule(config),strict=True):
        k = expected["case"]
        reps = rounds[k]
        expected.update(rounds=reps,operations=reps*GROUP[k])
        _require(type(row) is dict and set(row)==set(expected)|{"left_ns","right_ns"}
                 and _seal({f:row[f] for f in expected})==_seal(expected),
                 "reordered or altered trials")
        times = [row[a+"_ns"] for a in ARMS]
        _require(all(valid(t) for t in times),"nonpositive, noninteger or invalid duration")
        if expected["pair"]>=0:
            samples[k].append(tuple(t/expected["operations"] for t in times))
            order[k].append(expected["first"])
    return samples,order


def _percentile(sorted_data,p):
    idx = (len(sorted_data)-1)*p
    lo = int(idx)
    return sorted_data[lo] + (idx-lo)*(sorted_data[lo+1]-sorted_data[lo])


def _diagnose(values, order=None):
    def ratio(part):
        return sum(x for x,_ in part)/sum(y for _,y in part)
    half = len(values)//2
    early, late = ratio(values[:half]),ratio(values[-half:])
    ratios = [x/y for x,y in values]
    corr = None
    if len(ratios)>3 and len(set(ratios[:-1]))>1 and len(set(ratios[1:]))>1:
        corr = statistics.correlation(ratios[:-1],ratios[1:])
    diag = dict(first_half=early, last_half=late, half_shift=late/early-1, lag1=corr)
    if order is not None:
        ab,ba = (ratio([v for v,f in zip(values,order) if f==a]) for a in ARMS)
        diag.update(left_first=ab, right_first=ba, order_shift=ab/ba-1)
    return diag


def analyze(raw: dict, weights: list[float], confirm: bool, seed: int) -> dict:
    """Reconstruct paired data, calculate weighted means and bootstrap whole blocks."""
    cfg = _config(seed,confirm)
    _require(len(weights)==len(CASES) and all(type(w) in (int,float) and 0 <= w <= 1 for w in weights)
             and abs(math.fsum(weights)-1)<1e-9,"require five nonnegative case probabilities summing to one")
    pairs,order = _validate(raw,cfg)
    n = cfg["pairs"]
    weighted = [tuple(math.fsum(w*pairs[k][i][a] for k,w in zip(CASES,weights))
                      for a in range(2)) for i in range(n)]
    def point(values):
        l = math.fsum(x for x,_ in values)/n
        r = math.fsum(y for _,y in values)/n
        return dict(left_ns=l,right_ns=r,score=l/r,lower=None,upper=None)
    outcomes = {k:point(v) for k,v in pairs.items()}
    result = point(weighted)
    result.update(by_case=outcomes,pairs=n,weights=list(weights),worst_upper=None,
                  resamples=RESAMPLES if confirm else 0,
                  worst_slowdown=max(1/u["score"] for u in outcomes.values()))
    diag = {k:_diagnose(v,order[k]) for k,v in pairs.items()}
    wd = _diagnose(weighted)
    diagnostic = dict(weighted=wd,by_case=diag,
                      half_drift=max(abs(d["half_shift"]) for d in [wd,*diag.values()]),
                      order_drift=max(abs(d["order_shift"]) for d in diag.values()),
                      lag1_abs=max(abs(d["lag1"] or 0.0) for d in [wd,*diag.values()]),
                      batches_under_10ms=sum(r[a+"_ns"]<10**7 for r in raw["rows"]
                                             if r["pair"]>=0 for a in ARMS))
    result["diagnostics"] = diagnostic
    if confirm:
        rng = random.Random(f"bootstrap/{seed}")
        views = [weighted,*pairs.values()]
        draws = [[] for _ in views]
        worst = []
        for _ in range(RESAMPLES):
            ix = rng.choices(range(n), k=n)
            for v,draw in zip(views,draws):
                draw.append(sum(v[i][0] for i in ix)/sum(v[i][1] for i in ix))
            worst.append(max(1/d[-1] for d in draws[1:]))
        for out,distribution in zip([result,*outcomes.values()],draws):
            distribution.sort()
            out.update(lower=_percentile(distribution,0.025),upper=_percentile(distribution,0.975))
        result["worst_upper"] = _percentile(sorted(worst),0.975)
    json.dumps(result,allow_nan=False)
    return result
