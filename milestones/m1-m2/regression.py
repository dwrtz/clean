"""Fail-closed source and proof regressions. No invalid C candidate is executed."""
import json
from pathlib import Path
import tempfile

from check import (ARMS, ROOT, check_timing, export, inputs, prove,
                   render, target_ok, validate_replay)
from clv import Rejected


def mutate(src, old, new):
    if src.count(old.encode()) != 1:
        raise AssertionError("mutation must be unambiguous: "+old)
    return src.replace(old.encode(),new.encode())


# Stage 'proof' means that extraction succeeded and a required Lean goal
# failed. Some mutations fall outside the recognized C grammar instead.
CASES = [
  ("scalar","pass","swapped subtraction","(int)a[i] - (int)b[i]","(int)b[i] - (int)a[i]"),
  ("avx2","pass","permuted reduction","lanes[0] + lanes[1]","lanes[1] + lanes[0]"),
  ("avx2","pass","larger tail","n - i >= 32u","n - i >= 64u"),
  ("scalar","proof","starts at one","i = 0;","i = 1;"),
  ("scalar","proof","reads past end","i < n","i <= n"),
  ("scalar","proof","wrong sign","d < 0","d > 0"),
  ("scalar","proof","zero stride","i++;","i += 0u;"),
  ("scalar","proof","step skips bytes","i++;","i += 2u;"),
  ("scalar","proof","wrong operand","(int)b[i]","(int)a[i]"),
  ("scalar","proof","intermediate signed overflow","(int)a[i]","((int)a[i] + 2147483647 - 2147483647)"),
  ("avx2","proof","tail reads past end","i < n","i <= n"),
  ("avx2","proof","tail wrong sign","d < 0","d > 0"),
  ("avx2","proof","short span for load","n - i >= 32u","n - i >= 31u"),
  ("avx2","proof","wrong vector step","i += 32u;","i += 31u;"),
  ("avx2","proof","double-counted lane","lanes[3];","lanes[2];"),
  ("avx2","proof","8-byte cleanup overread","n - i >= 8u","n - i >= 7u"),
  ("avx2","proof","8-byte cleanup stride","i += 8u;","i += 4u;"),
  ("avx2","unsupported","cleanup source offset","&u, a + i, 8","&u, a + i + 1, 8"),
  ("avx2","unsupported","wide cleanup copy","&u, a + i, 8","&u, a + i, 16"),
  ("avx2","unsupported","uninitialized upper half","u = _mm_setzero_si128();","u;"),
  ("avx2","unsupported","same operand in cleanup","_mm_sad_epu8(u, v)","_mm_sad_epu8(v, v)"),
  ("avx2","unsupported","skip cleanup contribution","s += low;","s += 0;"),
  ("avx2","unsupported","wrong cleanup reduction","&low, &sums","&low, &u"),
  ("avx2","unsupported","wrap-prone guard","n - i >= 32u","i + 32u <= n"),
  ("avx2","unsupported","skipped lane"," + lanes[2]",""),
  ("avx2","clang","invalid lane","lanes[3];","lanes[4];"),
  ("avx2","unsupported","wrong lane addition","_mm256_add_epi64","_mm256_add_epi32"),
  ("avx2","unsupported","wrong SAD argument","_mm256_sad_epu8(x, y)","_mm256_sad_epu8(x, x)"),
  ("avx2","unsupported","wrong source offset","a + i, sizeof x","a + i + 1, sizeof x"),
  ("avx2","unsupported","mismatched copy length","sizeof x","16"),
  ("scalar","unsupported","32-bit accumulator","uint64_t s = 0","uint32_t s = 0"),
  ("scalar","unsupported","read at wrong offset","a[i]","a[i+1]"),
  ("scalar","unsupported","incompatible signed cast","(int)a[i]","(int)(signed char)a[i]"),
  ("scalar","unsupported","early return","uint64_t s = 0;","if (n == 17) return 0; uint64_t s = 0;"),
  ("scalar","unsupported","extra declaration","return s;\n}","return s;\n}\nint other;"),
  ("scalar","unsupported","new alias constraint","*a,","*restrict a,"),
  ("scalar","unsupported","conditional source","return s;","#ifdef __OPTIMIZE__\nreturn 0;\n#endif\nreturn s;"),
  ("scalar","contract","contract mutation","Sad.exact_v1","Sad.anything"),
  ("scalar","clang","invalid C","return s;","return missing;"),
]


def main():
    src=inputs()
    total=0

    def attempt(label, want, action):
        nonlocal total
        try:
            action()
        except Rejected as e:
            if e.stage != want:
                raise AssertionError(f"{label} expected {want}, got {e.stage}: {e}") from e
            if want == "proof" and ("Checked.lean:" not in str(e) or "error:" not in str(e)):
                raise AssertionError("test requires a Lean error, got "+str(e))
        else:
            if want != "pass":
                raise AssertionError(f"{label} unexpectedly accepted")
        total += 1
        display = "accepted" if want == "pass" else "reject/"+want
        print(f"PASS  {display:20s} {label}",flush=True)

    with tempfile.TemporaryDirectory() as td:
        d=Path(td)
        terms={v:export(d,src[v],v) for v in ARMS}
        text=render(terms)
        attempt("unmodified theorem","pass",lambda:prove(d,text))
        for v,stage,label,old,new in CASES:
            def run_one():
                candidate=mutate(src[v],old,new)
                changed={**terms,v:export(d,candidate,v)}
                if terms[v]==changed[v]:
                    raise AssertionError(f"{label} mutation silently ignored")
                prove(d,render(changed))
            attempt(label,stage,run_one)
        if not target_ok("avx avx2") or target_ok("avx") or target_ok("avx2") or target_ok("avx avx21"):
            raise AssertionError("invalid ISA target selection")
        print("PASS  target       AVX2 and OS availability policy (synthetic flags)")
        total+=1
        ev=ROOT/"evidence"
        saved=json.loads((ev/"report.json").read_text())
        attempt("stale generated proof","binding",lambda:validate_replay(ev,saved,text+b"-- edit\n"))
        attempt("changed compilation settings","binding",
                lambda:validate_replay(ev,{**saved,"flags":["-O0"]},text))
        attempt("unrelated benchmark objects","binding",lambda:check_timing(
            {"kernels":{v:{"object":"wrong"} for v in ARMS}},ev/"timing_first"))
        attempt("admitted proof rejected","proof",lambda:prove(d,text.replace(
            b"rw [scalar_checked a b n hn, avx2_checked a b n hn]",b"sorry")))
        def axiom_test():
            candidate=text.replace(b"theorem same_result","axiom bogus : ∀ {k : Nat}, k ≤ U32 → False\ntheorem same_result".encode()).replace(
                b"rw [scalar_checked a b n hn, avx2_checked a b n hn]",b"exact False.elim (bogus hn)")
            prove(d,candidate)
        attempt("custom axiom rejected","audit",axiom_test)
        ctl=ROOT/"evidence/original"
        original=json.loads((ctl/"report.json").read_text())
        attempt("reuse original plan on optimized body","binding",
                lambda:validate_replay(ctl,original,text))
        def gate_test():
            z=json.loads((ctl/"timing_repeat"/"summary.json").read_text())
            if not z["aggregate_guard_pass"] or z["critical_guard_pass"]:
                raise AssertionError("expected initial candidate's aggregate pass and critical-case rejection")
        attempt("large win with critical-case regression stays ineligible","pass",gate_test)
    print(f"{total} checks passed.")


if __name__=="__main__":
    main()
