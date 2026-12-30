"""Emit native query engines from a small typed plan. No JIT or proof runtime."""
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "overlap"))
import race
import release
from race import BLOOD, BUILD, check, digest, read, save, run

BASE = BUILD / "m4/verified"
CONTROL = {"cgrep": BUILD / "m4/cgrep", "cjq": BUILD / "cjq"}
UNITS = {"cgrep": "3", "cjq": "6"}
ENGINE = {"grep.in": "QueryG.h", "json.in": "QueryJ.h"}
POS = ["0", "1", "w/2", "w-1"]
# C expressions, per-block probe selection, unroll factor and brace prediction.
# Proof witnesses are checked against BOTH actual headers, even on a mixed plan.
DEFAULTS = dict(guard=64, stride=64, possible="q_possible(p,key,a,b)",
                after="w", spacing=4, printable=95, compare=">=", emit="chosen[j]")
SEARCH = {
    "ends": (0, 3, 2, 0),
    "inner": (2, 1, 4, 1),
    "single": (0, 0, 1, 0),
    "wide": (0, 2, 8, 0),
    "packed": (0, 1, 4, 0),
    "paired": (0, 1, 2, 1),
    "split": (0, 3, 8, 1),
}


def plan(g, j):
    a, b = SEARCH[g][:2]
    n, h = SEARCH[j][2:]
    return dict(DEFAULTS, anchor=POS[a], second=POS[b], rows=n, hint=h,
                packed=int(g in ("wide", "packed", "paired", "split")),
                split=int(g in ("paired", "split")))


def render(path, params):
    return re.sub(r"@(\w+)@", lambda m: str(params[m[1]]), (HERE / path).read_text())


def inject(path, line, insertion, before=False):
    text = path.read_text()
    check(text.count(line) == 1, f"changed callsite in {path}")
    path.write_text(text.replace(line, insertion + "\n" + line if before else line + "\n" + insertion))


def candidate(src, params):
    shutil.copytree(BASE / "source", src)
    for template, name in ENGINE.items():
        (src / name).write_text(render(template, params))
    inject(src / "cgrep.c",
           "static void scan(struct search *s, const unsigned char *p, size_t length) {",
           '#include "QueryG.h"', True)
    inject(src / "cgrep.c",
           "    if (length < s->right.width || length - s->right.width < s->left.width) return;",
           "    if (query_eligible(s)) { s->found+=query_count(p,length,s); return; }")
    inject(src / "cjq.c",
           "static int run(const struct query *q,const char *p,const char *end,struct buffer *out) {",
           '#include "QueryJ.h"', True)
    inject(src / "cjq.c", "    if (!learn(&l,q,p,end)) return 0;",
           "    (void)q_rows(q,&l,&p,end,out);")


def build(root, san=False):
    binaries = {}
    for tool, n in UNITS.items():
        out = root / "build" / (tool + ("-san" if san else ""))
        run(root, "sh", BLOOD / "tune/build.sh", tool, n + ("-san" if san else "-o3"), out)
        binaries[tool] = digest(out)
    return binaries


def quick(root, params):
    dst = root / "build/verified"
    candidate(dst / "source", params)
    for name in ("Search", "Query"):
        (dst / name).mkdir()
        shutil.copyfile(BASE / name / "checked.c", dst / name / "checked.c")
    return build(root)


def controls():
    release.main(True)
    check(digest(CONTROL["cjq"]) == "2a2f749d856762a073d20f264e2d9015dd15fe7d7317ce1ba368496f38f695e7",
          "unexpected cjq control")
    return {k: digest(v) for k, v in CONTROL.items()}


def witness(x):
    def pos(s):
        return [".first", ".next", ".middle", ".last"][POS.index(s)]

    args = [x["guard"], x["stride"], pos(x["anchor"]), pos(x["second"]),
            x["possible"] == DEFAULTS["possible"], bool(x["packed"]), bool(x["split"]),
            x["after"] == "w", x["rows"], bool(x["hint"]), x["spacing"], x["printable"],
            x["compare"] == ">=", x["emit"] == "chosen[j]"]
    return (HERE / "QueryAgent.lean").read_text().replace("@plan@", ", ".join(str(a).lower() for a in args))


def project(src, full):
    files = sorted(p for p in src.iterdir() if p.suffix in (".lean", ".h", ".c"))
    ledger = src / "inputs.sha256"
    ledger.write_text("".join(f"{digest(p)}  {p.name}\n" for p in files))
    pins, modules = (HERE / "contract.clean").read_text().split("\n\n", 1)
    body = (race.RESULTS / "proof/run.clean").read_text().split("\n", 1)[1] if full else ""
    spec = src / "run.clean"
    spec.write_text(f"manifest {digest(ledger)} inputs.sha256\n{pins}\n{body}\n{modules}")
    return dict(source=digest(ledger), recipe=digest(spec))


def prepare(root, params, full=False):
    src = root / "src"
    if full:
        candidate(src, params)
    else:
        src.mkdir(parents=True)
        for template, name in ENGINE.items():
            (src / name).write_text(render(template, params))
    for unit in ("QuerySpec", "QuerySource", "QueryProof"):
        shutil.copy(HERE / (unit + ".lean"), src)
    (src / "QueryAgent.lean").write_text(witness(params))
    return project(src, full)


def verify(root, full=False, negative=None):
    dst = root / "build/verified"
    check(not dst.exists(), "verification destination already in use")
    dst.parent.mkdir(exist_ok=True)
    proof = root / "proof.txt"
    start = time.monotonic()
    with proof.open("w") as f:
        try:
            run(root, race.VERIFY, "verify", "src/run.clean", dst, stdout=f, stderr=subprocess.STDOUT)
            passed = True
        except subprocess.CalledProcessError:
            passed = False
    elapsed = round(time.monotonic() - start, 3)
    receipt = dst / "verified"
    if negative:
        logs = proof.read_text() + "".join(p.read_text() for p in dst.glob("*.log"))
        check(not passed and not receipt.exists() and negative in logs,
              f"wrong rejection, expected {negative!r} in {root}")
    else:
        check(passed and receipt.read_text().strip() == f"{26 if full else 3} checked units and modules",
              f"verification failed, see {root}")
        src = dst / "source"
        run(src, "sha256sum", "--quiet", "--strict", "-c", "inputs.sha256")
        check(digest(src / "inputs.sha256") == digest(root / "src/inputs.sha256"), "stale capture")
    return dict(verified=passed, seconds=elapsed, log=digest(proof))
