"""Decision, evidence binding and proposal ownership checks. No timer required."""
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_promotion import check_source
from optimize import BASE, FLAGS, ROOT, decide, digest, files, proposal_files, select, validate


def trial():
    order = [BASE, "verified", "unsupported"]
    pair = order[:2]
    return dict(
        policy=dict(tasks=["a", "b"], screen=1, pairs=2, min_speedup=1.02, min_wins=.70),
        attempts={c: dict(tested=True, verified=c in pair, artifact=c) for c in order},
        order=order, frozen={c: c for c in pair},
        screen=[dict(task=t, order=order, seed=i, ns=dict(zip(order, [100, 90, 60])))
                for i, t in enumerate("ab")],
        confirmation=[dict(task=t, order=pair if i < 2 else pair[::-1], seed=i+20,
                           ns=dict(zip(pair, [100, 90]))) for i, t in enumerate("abab")])


class Policy(unittest.TestCase):
    def test_fast_unverified_candidate(self):
        result = decide(trial())
        self.assertEqual(result["decision"], "PROMOTE")
        self.assertEqual(result["challenger"], "verified")
        self.assertEqual(result["gap"], .5)

    def test_failed_proofs(self):
        for name in (BASE, "verified"):
            run = trial()
            run["attempts"][name]["verified"] = False
            self.assertIsNone(select(run)["challenger"])
            self.assertEqual(select(run)["decision"], "KEEP")

    def test_inconclusive(self):
        run = trial()
        for row in run["confirmation"]:
            row["ns"]["verified"] = 99
        self.assertEqual(decide(run)["reason"], "inconclusive")
        for row in run["confirmation"]:
            row["ns"]["verified"] = 50 if row["task"] == "a" else 100
        self.assertEqual(decide(run)["decision"], "KEEP")

    def test_regression_even_if_aggregate_wins(self):
        run = trial()
        for row in run["confirmation"]:
            row["ns"]["verified"] = 50 if row["task"] == "a" else 101
        self.assertEqual(decide(run)["reason"], "workload regression")

    def test_invalid_pair_sets(self):
        for message, mutate in [
            ("incomplete", lambda r: r["confirmation"].pop()),
            ("unbalanced", lambda r: r["confirmation"][0]["order"].reverse()),
            ("duplicate", lambda r: r["confirmation"][0].update(seed=21)),
            ("holdout reused", lambda r: r["confirmation"][0].update(seed=0)),
            ("bad duration", lambda r: r["confirmation"][0]["ns"].update(verified=0)),
            ("different finalist", lambda r: r["frozen"].update(verified="other")),
        ]:
            with self.subTest(message=message):
                run = trial()
                mutate(run)
                with self.assertRaisesRegex(ValueError, message):
                    decide(run)

    def test_source_binary_and_proof_are_bound(self):
        with tempfile.TemporaryDirectory() as work:
            d = Path(work) / BASE
            (d / "input").mkdir(parents=True)
            (d / "proof/source").mkdir(parents=True)
            paths = ("input/a.h", "proof/source/a.h", "test", "proof/verified", "proof.log")
            for name in paths:
                (d / name).write_bytes(b"original")
            a = dict(tested=True, verified=True, inputs=files(d / "input"),
                     snapshot=files(d / "proof/source"), artifact=digest(d / "test"),
                     receipt=digest(d / "proof/verified"), proof_log=digest(d / "proof.log"))
            run = dict(attempts={BASE: a})
            validate(run, d.parent, BASE)
            for name in paths:
                (d / name).write_bytes(b"changed")
                with self.assertRaises(ValueError):
                    validate(run, d.parent, BASE)
                (d / name).write_bytes(b"original")
            a["verified"] = False
            with self.assertRaisesRegex(ValueError, "unexpected verification"):
                validate(run, d.parent, BASE)

    def test_proposal_cannot_replace_owner(self):
        with tempfile.TemporaryDirectory() as work:
            d = Path(work)
            (d / "k.h").write_text("C")
            (d / "Agent.lean").write_text("Lean")
            self.assertEqual(proposal_files(d, "k.h", ["Agent.lean"])["k.h"], b"C")
            (d / "Spec.lean").write_text("False")
            with self.assertRaisesRegex(ValueError, "permitted proof"):
                proposal_files(d, "k.h", ["Agent.lean"])

    def test_check_promoted_checkout(self):
        with tempfile.TemporaryDirectory() as work:
            p = Path(work)
            run = trial()
            spec = dict(header="kernel.h", flags=[])
            run["policy"].update(targets=dict(local=spec), inputs=["kernel.h", "Proof.lean"],
                                 recipe="owner.clean")
            run.update(target="local", flags=FLAGS, driver=digest(ROOT / "toolchain/optimize.py"))
            run["result"] = decide(run)
            project = p / "project.json"
            project.write_text(json.dumps(run["policy"]))
            (p / "owner.clean").write_text("module Proof.lean\n")
            src = p / "src"
            src.mkdir()
            for name in ("Simd.lean", "bench.h"):
                (src / name).write_bytes((ROOT / "toolchain/simd" / name).read_bytes())
            for name in run["policy"]["inputs"]:
                (p / name).write_text(name)
                (src / name).write_bytes((p / name).read_bytes())
            manifest = src / "inputs.sha256"
            manifest.write_text("".join(f"{h}  {n}\n" for n, h in files(src).items()))
            snapshot = files(src)
            (src / "run.clean").write_text(f"manifest {digest(manifest)} inputs.sha256\n"
                                          + (p / "owner.clean").read_text())
            run["attempts"]["verified"].update(inputs=files(src), snapshot=snapshot,
                                                receipt="ok", proof_log="log")
            self.assertEqual(check_source(project, run), ("kernel.h", digest(p / "kernel.h")))
            for name in ("kernel.h", "Proof.lean", "owner.clean"):
                old = (p / name).read_bytes()
                (p / name).write_bytes(old + b"changed")
                with self.assertRaisesRegex(ValueError, "changed"):
                    check_source(project, run)
                (p / name).write_bytes(old)


if __name__ == "__main__":
    unittest.main()
