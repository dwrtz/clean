"""Exploratory public controls. Vary only the worker limit for numbered searches."""
import shutil
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "stream"))
import trial
from trial import (BLOOD, BUILD, FLAGS, REPLAY, SRC, SCREEN_SEED, check, digest, generate,
                   inspect, oracle, production, read, run, sample, save, score)

ORDER = ("batch4", "list5", "batch6", "list3", "batch5", "list4", "batch3")


def header(src, key):
    tree = src / "tree.h"
    if key.startswith("batch"):
        trial.prepare(src, "batch")
    limit = int(key[-1])
    if limit < 6:
        old = "    while (active<jobs && active<TREE_THREADS"
        gate = ("    if (p->numbers && !single && !sort && jobs>" + str(limit)
                + ") jobs=" + str(limit) + ";\n")
        text = tree.read_text()
        check(text.count(old) == 1, "changed thread creation site")
        tree.write_text(text.replace(old, gate + old))
    return digest(tree)


def public(out):
    d = out / "screen"
    d.mkdir()
    run(BLOOD, "cp", "-cR", BUILD / "corpus/compiler", d / "compiler")
    trees = {t: generate(t, SCREEN_SEED, d / t) for t in ("flat", "skew")}
    trees["compiler"] = inspect(d / "compiler")
    refs = oracle(out, d, "screen")
    prior = read(trial.ARCHIVE / "screen-freeze.json")
    check(trees == prior["trees"] and refs == prior["oracles"], "changed public workloads")
    return trees, refs


def setup(out):
    info = production()
    out.mkdir()
    run(BLOOD, "clang", *FLAGS, "-Ibuild/verified", "tune/loop.c", "-lm", "-o", out / "runner")
    info["runner"] = digest(out / "runner")
    info["generated"] = digest(SRC.parent / "Search/checked.c")
    info["binaries"] = {"stock": trial.compile_tool(out, "stock")}
    info["trees"], info["oracles"] = public(out)
    prev = read(trial.ARCHIVE / "screen-freeze.json")
    check(info["binaries"]["stock"] == prev["binaries"]["stock"]
          and info["runner"] == prev["runner"], "wrong control")
    return info


def collect(out):
    info = setup(out)
    info["script"] = digest(Path(__file__))
    info["order"] = ORDER
    for key in ORDER:
        root = out / ("src-" + key)
        src = root / "build/verified/source"
        shutil.copytree(SRC, src)
        shutil.copytree(SRC.parent / "Search", src.parent / "Search")
        source = header(src, key)
        run(root, "sh", BLOOD / "tune/build.sh", "cgrep", "3-o3", out / key)
        info["binaries"][key] = dict(source=source, binary=digest(out / key))
    save(out / "widths.json", info)
    for key in ORDER:
        print(key, sample(out, "screen", key, out / "screen"), flush=True)


def replay(out, native=False):
    info = read(out / "widths.json")
    prev = read(trial.ARCHIVE / "screen-freeze.json")
    check(info["script"] == digest(Path(__file__)) and tuple(info["order"]) == ORDER
          and all(info[k] == prev[k] for k in ("trees", "oracles", "runner", "flags", "ledger"))
          and info["binaries"]["stock"] == prev["binaries"]["stock"]
          and info["binaries"]["batch6"]["binary"] == prev["binaries"]["batch"]["binary"],
          "wrong width controls")
    for key in ORDER:
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            src = root / "build/verified/source"
            if native:
                shutil.copytree(SRC, src)
                shutil.copytree(SRC.parent / "Search", src.parent / "Search")
            else:
                src.mkdir(parents=True)
                shutil.copyfile(BLOOD / "tree.h", src / "tree.h")
            check(header(src, key) == info["binaries"][key]["source"], "wrong width " + key)
            if native:
                run(root, "sh", BLOOD / "tune/build.sh", "cgrep", "3-o3", root / key)
                check(digest(root / key) == info["binaries"][key]["binary"], "wrong build " + key)
        print(key, score(REPLAY, "screen", out / (key + ".csv")))


if __name__ == "__main__":
    collect(Path(sys.argv[1]).resolve())
