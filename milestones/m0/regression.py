"""Positive controls, mutations, and replay checks. Run with python3 regression.py."""
from pathlib import Path
import tempfile
from clv import ROOT, Rejected, verify


def expect(label, outcome, action):
    try:
        action()
    except Rejected as e:
        if outcome != e.stage:
            raise RuntimeError(f"{label}: expected {outcome}, got {e.stage}: {e}") from e
        if outcome == "proof" and "unsolved goals" not in str(e):
            raise RuntimeError(f"Unexpected checker failure: {e}") from e
    else:
        if outcome != "pass":
            raise RuntimeError(f"{label}: accepted despite expected {outcome}")
    print(f"PASS  {outcome:12s} {label}",flush=True)


def main():
    basic=(ROOT/"examples/difference.c").read_text()
    order=(ROOT/"examples/ordered.c").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp)/"candidate.c"
        ev=Path(tmp)/"evidence"
        p.write_text(basic)
        expect("local variable and explicit promotions","pass",lambda:verify(p,dest=ev))
        expect("reconstruct original evidence","pass",lambda:verify(p,replay=ev))
        p.write_text(order)
        expect("same theorem, different body cannot reuse stale evidence","binding",lambda:verify(p,replay=ev))
        expect("equivalent ordered subtraction","pass",lambda:verify(p))
        p.write_text(basic)
        with (ev/"Checked.lean").open("a") as out:
            out.write("-- intentional modification\n")
        expect("edited generated theorem","binding",lambda:verify(p,replay=ev))
        cases=[
            ("equal inputs may take either path","pass",order.replace(">=",">")),
            ("parameter names do not control binding","pass",basic.replace("char a","char left").replace("(int)a","(int)left")),
            ("unselected branch is never evaluated","pass",basic.replace("return d","return a > 255 ? a + 2147483647 : d")),
            ("inverted sign test","proof",basic.replace("d < 0","d > 0")),
            ("wrong operand","proof",order.replace("a - b","a - a")),
            ("one wrong boundary","proof",basic.replace("d < 0","d < -1")),
            ("intermediate overflow despite cancellation","proof",basic.replace("(int)a - (int)b","((int)a + 2147483647) - 2147483647 - (int)b")),
            ("wrong public contract","contract",basic.replace("Byte.distance","Byte.other")),
            ("signed parameter","unsupported",basic.replace("unsigned char a","signed char a")),
            ("narrowing conversion","unsupported",order.replace("a >= b","(signed char)a >= b")),
            ("unexpected return before body","unsupported",basic.replace("int d =", "if (a == 17) return 0; int d =")),
            ("unbound self-reference","unsupported",basic.replace("(int)a - (int)b","d")),
            ("unexpected declaration","unsupported",order+"int secret;\n"),
            ("preprocessor-dependent source","unsupported",order+"#ifdef __OPTIMIZE__\n#endif\n"),
            ("compiler error after a valid function","clang",order+"int ; unknown ;\n")
        ]
        for label,outcome,text in cases:
            p.write_text(text)
            expect(label,outcome,lambda:verify(p))
    print(f"{len(cases)+5} checks passed.")


if __name__=="__main__":
    main()
