"""Post-run source check for the two original claim policies and their retirement guard."""
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from recipes import (BLOOD, BUILD, HERE, LEGACY, RESULTS, check, digest, header,
                     legacy, race, read, run)

# This is a projection of one decision under the lock. Match the entire
# entry through the return, including the recheck after pthread_cond_wait.
ENTRY = """static void tree_drain(struct tree_worker *w) {
    struct tree_plan *p=w->plan;
    struct tree_pool *q=p->pool;
    struct tree_job local[TREE_BATCH];
    int returning=0;
    for (;;) {
        pthread_mutex_lock(&q->lock);
        if (returning) @RELEASE@;
        while (!q->count && q->active@THRESHOLD@) {
            ++q->sleepers;
            pthread_cond_wait(&q->ready,&q->lock);
            --q->sleepers;
        }
        if (!q->count) {
            if (returning && q->sleepers) pthread_cond_broadcast(&q->ready);
            pthread_mutex_unlock(&q->lock);
            return;
        }
"""


def translate(tree):
    pattern = re.escape(ENTRY).replace("@RELEASE@", r"(--q->active|q->active-=[1-9])")
    pattern = pattern.replace("@THRESHOLD@", r"(>[0-9])?")
    matches = re.findall(pattern, tree)
    check(len(matches) == 1 and tree.count("static void tree_drain(") == 1,
          "unsupported worker transition")
    release, guard = matches[0]
    delta = 1 if release.startswith("--") else int(release[-1])
    threshold = int(guard[1:]) if guard else 0
    return f"""#include <stdint.h>

uint64_t cl_after(uint64_t active, uint64_t returning) {{
    return returning == 0ULL ? active : active - {delta}ULL;
}}

uint64_t cl_poll(uint64_t ready, uint64_t active) {{
    return ready == 0ULL ? (active > {threshold}ULL ? 1ULL : 0ULL) : 2ULL;
}}
"""


def verify(root, tree, label, unit, obligation=None):
    d = root / label
    d.mkdir()
    (d / "tree.h").write_text(tree)
    actual = (d / "tree.h").read_text()
    if unit == "Gate":
        (d / "gate.c").write_text(translate(actual))
        recipe = (HERE / "gate.clean").read_text()
    else:
        (d / "legacy.c").write_text(legacy(actual))
        recipe = "".join(line + "\n" for line in (HERE / "units.clean").read_text().splitlines()
                         if line.endswith(" Legacy.lean"))
    shutil.copyfile(HERE / (unit + ".lean"), d / (unit + ".lean"))
    ledger = d / "inputs.sha256"
    ledger.write_text("".join(f"{digest(f)}  {f.name}\n" for f in sorted(d.iterdir())))
    (d / "project.clean").write_text(f"manifest {digest(ledger)} inputs.sha256\n" + recipe)
    p = subprocess.run([race.VERIFY, "verify", "project.clean", "out"], cwd=d, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
    (d / "proof.txt").write_text(p.stdout)
    out = d / "out"
    run(d, "sha256sum", "--quiet", "--strict", "-c", "inputs.sha256")
    check(digest(out / "source/tree.h") == digest(d / "tree.h") and
          digest(out / unit / "input.c") == digest(d / (unit.lower() + ".c")), "different snapshot")
    if not obligation:
        check(p.returncode == 0 and (out / "verified").is_file(), p.stdout)
        print("Verified", label, flush=True)
        return
    check(p.returncode != 0 and not any((out / f).exists() for f in ("verified", ".verified")),
          "accepted " + label)
    lines = (out / unit / (unit + ".lean")).read_text().splitlines()
    start = next(i for i, line in enumerate(lines, 1) if line.startswith("theorem " + obligation + " "))
    end = next((i for i, line in enumerate(lines, 1) if i > start and line.startswith("theorem ")),
               len(lines) + 1)
    errors = re.findall(unit + r"\.lean:(\d+):\d+: error: omega", p.stdout)
    check(any(start <= int(n) < end for n in errors), "wrong rejection\n" + p.stdout)
    print("Rejected", label, "at", obligation, flush=True)


def main():
    BUILD.mkdir(exist_ok=True)
    root = Path(tempfile.mkdtemp(dir=BUILD, prefix="handoff-source."))
    print("Source mutation logs in", root, flush=True)
    info = read(RESULTS / "screen-freeze.json")
    trees = {}
    for n in ("m4", "burst", *LEGACY):
        src = root / n
        src.mkdir()
        shutil.copyfile(BLOOD / "tree.h", src / "tree.h")
        header(src, n)
        check(digest(src / "tree.h") == info["binaries"][n]["source"], "different timed tree")
        trees[n] = (src / "tree.h").read_text()
    check(len({translate(t) for t in trees.values()}) == 1, "different retirement rules")
    check(len({legacy(trees[n]) for n in LEGACY}) == 1, "different legacy claims")
    verify(root, trees["m4"], "incumbent", "Gate")
    verify(root, trees["direct4"], "challenger", "Gate")
    verify(root, trees["direct4"], "claim", "Legacy")
    cases = [
        ("early", "m4", "&& q->active)", "&& q->active>1)", "Gate", "cl_poll_spec"),
        ("double", "direct4", "--q->active;", "q->active-=2;", "Gate", "cl_after_spec"),
        ("reserve", "direct4", "q->count>=TREE_THREADS", "q->count>=5", "Legacy", "cl_legacy_spec"),
    ]
    for label, name, old, new, unit, theorem in cases:
        check(trees[name].count(old) == 1, "changed mutation site")
        verify(root, trees[name].replace(old, new), label, unit, theorem)


if __name__ == "__main__":
    main()
