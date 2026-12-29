"""AArch64 layout controls only. No assembly variant is eligible to ship."""
import argparse
import hashlib
import json
import os
import random
import re
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
BLOOD = HERE.parent
FLAGS = ["-std=c17", "-O3", "-D_DARWIN_C_SOURCE", "-Wall", "-Wextra", "-Werror",
         "-Ibuild/verified", "build/verified/source/g3.c", "-pthread"]
ARGS = ["--strict-fast", "-j1", "-c", "lib"]
ROUNDS = 24
# _count_short starts at 0x410c in the new CLI, 0x40e8 before the dispatch.
PADS = (0, 92, 20, 52, 84, 116)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def packages(seed):
    rng = random.Random(seed)
    rows = []
    for j in range(512):
        stem = rng.choice(["lib", "lib", "lib", "pkg", "gui", "dev", "doc", "app"])
        text = f"Package: {stem}{rng.getrandbits(40):x}-{j} "
        text += rng.choice(["depends=libc", "libffi libssl", "source=core", "arch=arm64"])
        rows.append(text.encode() + b" x" + b"a"*rng.randrange(14, 184) + b"\n")
    return b"".join(rng.choices(rows, k=262144)) + b"lib"


def symbols(binary):
    data = subprocess.check_output(["nm", "-n", binary], text=True)
    return {n: int(pc, 16) for pc, n in re.findall(r"^([0-9a-f]+) [Tt] (\S+)$", data, re.M)}


def instructions(binary):
    data = subprocess.check_output(["otool", "-tv", binary], text=True)
    start = symbols(binary)["_count_short"]
    body = data.split("\n_count_short:\n")[1].split("\n_", 1)[0].splitlines()
    # The adjacent .space bytes disassemble as zero words after the return.
    while body and body[-1].endswith("\tudf\t#0x0"):
        body.pop()
    if not body or not body[-1].endswith("\tret"):
        raise ValueError("unexpected function boundary")

    def relative(m):
        pc = int(m[0], 16)
        return str(pc-start) if start <= pc < start+4*len(body) else m[0]
    ops = [re.sub(r"0x1[0-9a-f]{8}", relative, line.split("\t", 1)[1]) for line in body]
    return hashlib.sha256("\n".join(ops).encode()).hexdigest()


def builds(home, before, out):
    frozen = json.loads((BLOOD / "compact/results/apple/cli-freeze.json").read_text())
    bins = {"previous": before, "compact": home / "build/cgrep"}
    for name, key in (("previous", "before"), ("compact", "after")):
        if digest(bins[name]) != frozen["binaries"][key]:
            raise ValueError("expected the original M4 pair")
    if digest(home / "build/verified/source/inputs.sha256") != frozen["ledgers"]["after"]:
        raise ValueError("wrong source capture")
    subprocess.run(["sha256sum", "--quiet", "-c", "inputs.sha256"],
                   cwd=home / "build/verified/source", check=True)
    assembly = out / "current.s"
    subprocess.run(["clang", *FLAGS, "-S", "-o", assembly], check=True, cwd=home)
    text = assembly.read_text()
    variants, ops = [], set()
    for pad in PADS:
        name = f"pad{pad}"
        variant = out / (name+".s")
        # Unreachable padding straddles the whole function. All text
        # symbols other than _count_short must stay put across variants.
        variant.write_text(text.replace("\n_count_short:", "\n\t.space "+str(pad)+"\n_count_short:")
                           .replace("\n_count_adaptive:", "\n\t.space "+str(128-pad)+"\n_count_adaptive:"))
        subprocess.run(["clang", variant, "-o", out / "tool"], check=True)
        bins[name] = out / name
        (out / "tool").rename(bins[name])
        sym = symbols(bins[name])
        if sym.pop("_count_short") != symbols(bins["compact"])["_count_short"]+pad:
            raise ValueError("unexpected counter placement")
        variants.append(sym)
        ops.add(instructions(bins[name]))
    if len(ops) != 1 or any(s != variants[0] for s in variants):
        raise ValueError("layout changed other addresses or instructions")
    return bins, dict(flags=FLAGS, assembly=digest(assembly), function=ops.pop(),
                      pc={n: hex(symbols(p)["_count_short"]) for n,p in bins.items()},
                      binaries={n:digest(p) for n,p in bins.items()})


def measure(home, before):
    out = Path(tempfile.mkdtemp(prefix="layout.", dir=BLOOD / "build"))
    print(out, flush=True)
    bins, meta = builds(home, before, out)
    rng = random.Random(97912019)
    meta.update(compiler=subprocess.check_output(["clang","--version"],text=True).splitlines()[0],
                script=digest(Path(__file__)), args=ARGS, rows=[])
    path = out / "input"
    rg = Path(shutil.which("rg"))
    for binary in bins.values():
        subprocess.run([binary, *ARGS, BLOOD / "build/independent/Packages"],
                       check=True, stdout=subprocess.PIPE)
    for i in range(ROUNDS):
        if i % len(bins) == 0:
            order = list(bins)
            rng.shuffle(order)
        seed = rng.getrandbits(64)
        path.write_bytes(packages(seed))
        ref = subprocess.check_output([rg, *ARGS[1:], path])
        row = dict(order=order, seed=seed, count=int(ref), sha256=digest(path), ns={})
        for name in order:
            start = time.perf_counter_ns()
            result = subprocess.check_output([bins[name], *ARGS, path])
            row["ns"][name] = time.perf_counter_ns()-start
            if result != ref:
                raise ValueError("different output")
        order = order[1:]+order[:1]
        meta["rows"].append(row)
        (out / "layout.json").write_text(json.dumps(meta,indent=2)+"\n")
    if meta["binaries"] != {n:digest(p) for n,p in bins.items()}:
        raise ValueError("changed binaries")
    return meta


def report(data):
    rows = data["rows"]
    if len(rows) != ROUNDS:
        raise ValueError("incomplete layout controls")
    for name in data["pc"]:
        ns = [r["ns"][name] for r in rows]
        print(name,data["pc"][name],round(statistics.median(ns)/1e6,3),
              sum(t < r["ns"]["compact"] for t,r in zip(ns,rows)))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--report",type=Path)
    p.add_argument("--before",type=Path)
    p.add_argument("--home",type=Path,default=BLOOD)
    args=p.parse_args()
    os.environ.pop("RIPGREP_CONFIG_PATH",None)
    os.environ["LC_ALL"]="C"
    report(json.loads(args.report.read_text()) if args.report else measure(args.home,args.before.resolve()))
