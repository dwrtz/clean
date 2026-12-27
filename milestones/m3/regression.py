#!/usr/bin/env python3
"""Rerun the rejection controls against fresh Clang ASTs and Lean processes.
The C mutants are parsed, never executed. A wrong rejection stage is a test failure.
"""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import json
import re
import tempfile

from check import (ROOT, UNITS, Failed, check_timing, extract, prepare, prove,
                   render, sources, validate_replay)


def main():
    results = Counter()

    def expect(name, stage, fn, match=None):
        try:
            fn()
        except Failed as e:
            if e.stage != stage or (match and match not in str(e)):
                raise RuntimeError(f"{name} expected {stage} {match!r}, got "
                                   f"{e.stage} {str(e)[:300]}") from e
        else:
            if stage != 'ok':
                raise RuntimeError(f"{name} was accepted")
        results[stage] += 1
        print(f"PASS  {stage:11}  {name}", flush=True)

    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        prepare(d)
        raw = sources()
        terms = {u: extract(d, raw[u]) for u in UNITS}
        text = render(terms)
        expect("clean generated proofs", "ok", lambda: prove(d, text))

        def equivalent(u, code):
            if extract(d, code) != terms[u]:
                raise RuntimeError("Equivalent source produced a different program")

        for u in UNITS:
            renamed = re.sub(rb"\bv\b", b"vec", raw[u]).replace(b"i++;", b"i += 1;")
            expect(u + " parameter rename and unit stride", "ok",
                   lambda: equivalent(u, renamed))

        def change(name, unit, orig, repl, field=None, value=None, last=False):
            old, new = orig.encode(), repl.encode()
            src = raw[unit]
            pos = src.rindex(old) if last else src.index(old)
            edited = src[:pos] + new + src[pos+len(old):]

            def run():
                exported = extract(d, edited)
                if field is not None:
                    delta = field if isinstance(field, dict) else {field: value}
                    if exported != {**terms[unit], **delta}:
                        raise RuntimeError(f"{name} exported unexpected operands: {exported}")
                    prove(d, render({**terms, unit: exported}))

            expect(unit + " " + name, "proof" if field else "unsupported", run,
                   "decide" if field else None)

        free = "    if (v->data != NULL)\n        release32(v->data);\n"
        for place, unit in [("destroy", "loop"), ("reserve", "bulk")]:
            for count in (0, 2):
                change(f"{place} releases {count} times", unit, free, free*count,
                       place + "_frees", count, last=place == "reserve")

        change("nonempty init", "loop", "v->len = 0;", "v->len = 1;", "init_len", 1)
        change("fake capacity", "bulk", "v->cap = 0;", "v->cap = 1;", "init_cap", 1)
        change("skip copied word", "loop", "i++;", "i += 2;", "copy_step", 2)
        change("skip fill word", "bulk", "i++;", "i += 2;", "fill_step", 2)
        change("false success on OOM", "loop", "if (p == NULL)\n        return false;",
               "if (p == NULL)\n        return true;", "oom_success", True)
        change("different seed capacity", "bulk", "? 4 :", "? 3 :", "initial", 3)
        change("triple on growth", "loop", "v->cap * 2;", "v->cap * 3;", "factor", 3)
        change("empty pop succeeds", "bulk", "v->len == 0)\n        return false;",
               "v->len == 0)\n        return true;", "pop_empty", True)

        loop = raw["loop"].decode()
        whole = loop[loop.index("    uint32_t *p = alloc32(count);"):loop.index("    v->data = p;")]
        change("release before allocation", "loop", whole, free + whole.removesuffix(free),
               {"early": True, "reserve_frees": 0})
        change("read spare capacity", "loop", "i < v->len", "i < v->cap", "tail", True)
        push = loop[loop.index("{", loop.index("bool vec_push(")):loop.index("/*@ contract Vec.pop")]
        change("always fail push", "loop", push, "{ return false; }\n\n", "refuse", True)

        change("release before copy", "loop", "    size_t i = 0;", free + "    size_t i = 0;")
        change("access beyond length", "loop", "i < v->len", "i <= v->len")
        change("wrong allocation", "loop", "alloc32(count)", "alloc32(count - 1)")
        change("no overflow guard", "loop",
               "    if (count > SIZE_MAX / sizeof(uint32_t))\n        return false;\n", "")
        change("interior release", "loop", "release32(v->data);", "release32(v->data + 1);")
        change("wrong push index", "loop", "v->data[v->len] = x;", "v->data[v->cap] = x;")
        change("pop off by one", "loop", "v->len];", "v->len + 1];", last=True)
        change("metadata clobber", "loop", "v->cap = count;", "v->len = count;")
        change("misbound annotation", "loop", "Vec.reserve_v1", "Vec.resize_v1")
        change("extra definition", "loop", '#include "vec.h"', '#include "vec.h"\nint extra;')
        change("no empty guard", "bulk", "    if (v->len != 0)\n", "")
        change("copy tail", "bulk", "v->len * sizeof", "v->cap * sizeof")
        change("wrong byte size", "bulk", "v->len * sizeof(uint32_t)", "v->len * sizeof(uint64_t)")
        change("reversed copy", "bulk", "__builtin_memcpy(p, v->data,", "__builtin_memcpy(v->data, p,")

        normal = b"theorem loop_checked : API loopProgram := by\n  apply certify <;> decide"
        if text.count(normal) != 1:
            raise RuntimeError("proof template changed")
        injected = text.replace(normal, b"axiom extra : API loopProgram\n"
                                b"theorem loop_checked : API loopProgram := extra")
        hole = text.replace(normal, b"theorem loop_checked : API loopProgram := by sorry")
        expect("admitted proof", "proof", lambda: prove(d, hole), "sorry")
        expect("unapproved axiom", "audit", lambda: prove(d, injected), "unexpected axiom")

        ev = ROOT / "evidence"
        info = json.loads((ev / "report.json").read_bytes())
        expect("original evidence", "ok", lambda: validate_replay(ev, info, text))
        expect("stale generated proof", "binding",
               lambda: validate_replay(ev, info, text + b"\n"), "stale proof")
        wrong = deepcopy(info)
        wrong["flags"].append("-O0")
        expect("changed compiler flags", "binding",
               lambda: validate_replay(ev, wrong, text), "manifest")
        wrong = deepcopy(info)
        wrong["implementations"]["loop"]["object"] = "0"*64
        expect("different timed object", "binding",
               lambda: check_timing(wrong, ev / "timing"), "different objects")

    print(sum(results.values()), "checks passed", dict(sorted(results.items())))


if __name__ == "__main__":
    main()
