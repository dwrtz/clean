"""Rebuild each timed source from the same Apple checkout and pinned recipes."""
import re
import shutil
import sys
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
PREV = HERE.parent / "overlap"
sys.path.insert(0, str(PREV))
import race
from race import BLOOD, BUILD, SRC, check, digest, read, run, save, trial, widths

LEGACY = ("batch4", "direct4")
OPEN = {"opened": 1, "mix": 3}
ARMS = ("m4", "burst", *LEGACY, *OPEN)
RESULTS = HERE / "results"


def legacy(text):
    # Only this straight-line body, six-thread constant and fixed four-slot
    # local array are supported. No general C parsing or macro expansion.
    pre = """        if (!q->count) {
            if (returning && q->sleepers) pthread_cond_broadcast(&q->ready);
            pthread_mutex_unlock(&q->lock);
            return;
        }
        size_t n=0;
        do {
            const struct tree_job *j=&q->jobs[q->head];
            memcpy(local[n].path,j->path,j->length+1);
            local[n].length=j->length;
            local[n].dir=j->dir;
            local[n].leaf=j->leaf;
            ++n;
            q->head=cl_slot(q->head,1);
            --q->count;
        } while (q->count>="""
    post = """ && n<TREE_BATCH);
        int root_fd=q->root_fd;"""
    match = re.findall(re.escape(pre) + r"(TREE_THREADS|[1-9][0-9]?)" + re.escape(post), text)
    check(len(match) == 1 and text.count("static void tree_drain(") == 1 and
          text.count("TREE_THREADS=6, TREE_WIDE=16, TREE_DIRS=256, TREE_BATCH=4,") == 1 and
          text.count("struct tree_job local[TREE_BATCH];") == 1 and
          not re.search(r"#\s*(?:define|undef)\s+(?:TREE_THREADS|TREE_BATCH)\b", text),
          "unsupported claim loop")
    threshold = 6 if match[0] == "TREE_THREADS" else int(match[0])
    # After copy i the live count is ready-i. Replace its unsigned
    # comparison with ready >= i+threshold, avoiding an unchecked subtract.
    body = "4ULL"
    for i in (3, 2, 1):
        body = f"(ready >= {threshold+i}ULL ? {body} : {i}ULL)"
    return ("#include <stdint.h>\nuint64_t cl_legacy(uint64_t ready) {\n"
            "    return ready == 0ULL ? 0ULL : (ready <= 64ULL ? " + body + " : 0ULL);\n}\n")


def header(src, name):
    if name in LEGACY:
        if name == "direct4":
            trial.prepare(src, "direct")
            widths.header(src, "list4")
        else:
            widths.header(src, "batch4")
        (src / "legacy.c").write_text(legacy((src / "tree.h").read_text()))
        unit = "Legacy"
    else:
        check(name in ARMS, "unknown scheduler")
        meta = race.prepare(src, "burst" if name == "burst" else "eager")
        if name not in OPEN:
            return meta
        run(src, "patch", "-s", "-F", "0", "-i", HERE / "open.patch", "tree.h")
        (src / "tree.h.orig").unlink(missing_ok=True)
        tree = src / "tree.h"
        check(tree.read_text().count("OPEN_EVERY") == 1, "missing producer stride")
        tree.write_text(tree.read_text().replace("OPEN_EVERY", str(OPEN[name])))
        shutil.copyfile(HERE / "transfer.c", src / "transfer.c")
        unit = "Transfer"

    recipe = (src / "run.clean").read_text().split("\n", 1)[1]
    shutil.copyfile(HERE / (unit + ".lean"), src / (unit + ".lean"))
    pin, line = [s for s in (HERE / "units.clean").read_text().splitlines()
                 if s.endswith(" " + unit + ".lean")]
    if name in OPEN:
        shutil.copyfile(HERE / "Ownership.lean", src / "Ownership.lean")
        owner, module = (HERE / "owner.clean").read_text().split("\n", 1)
        pin += "\n" + owner
        recipe += module
    files = sorted(f for f in src.iterdir() if f.suffix in (".lean", ".c", ".h"))
    ledger = src / "inputs.sha256"
    ledger.write_text("".join(f"{digest(p)}  {p.name}\n" for p in files))
    config = src / "run.clean"
    config.write_text(race.project(recipe, pin, line, digest(ledger)))
    return dict(ledger=digest(ledger), project=digest(config), source=digest(src / "tree.h"))


def valid(src, name, meta):
    race.valid(src, meta)
    if name in LEGACY:
        check(legacy((src / "tree.h").read_text()) == (src / "legacy.c").read_text(),
              "stale claim translation")


def inputs():
    names = ("Legacy.lean", "Transfer.lean", "transfer.c", "Ownership.lean", "open.patch",
             "units.clean", "owner.clean", "recipes.py", "match.c", "contest.py",
             "handles.py", "handles.c", "protocol.md")
    files = [HERE / f for f in names] + [PREV / f for f in
             ("approved.sha256", "release.py", "evidence.py")]
    return {**race.inputs(), **{str(p.relative_to(BLOOD)): digest(p) for p in files}}
