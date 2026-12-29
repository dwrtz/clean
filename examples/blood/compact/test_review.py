"""Cross-check the original workload, unchanged references and fresh data."""
import hashlib
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.dont_write_bytecode = True
from review import BLOOD, HERE, ROOT, guarded, workspace

sys.path.insert(0, str(ROOT / "toolchain"))
sys.path.insert(0, str(BLOOD / "layout"))
import guard
from check_promotion import check_snapshot
from optimize import digest, decide, save

ARCHIVE = HERE / "results/apple"
PREVIOUS = BLOOD / "adaptive/results/apple"
EARLIER = BLOOD / "five/results/apple"


def load(folder, name="run.json"):
    return json.loads((folder / name).read_text())


def pilot(folder):
    lines = (folder / "pilot.jsonl").read_text().splitlines()
    return [json.loads(s) for s in lines[1:]]


class Compact(unittest.TestCase):
    def test_guarded_five(self):
        # Reconstruct the archived five-byte build inputs. Substitute only
        # the expensive native rebuild and timing, never the decision.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            d = workspace(root, False)
            sys.path.insert(0, str(d / "adaptive"))
            import process
            control = load(ARCHIVE, "cli-freeze.json")
            policy = process.policy(ARCHIVE, False)
            evidence = root / "vote"
            evidence.mkdir()

            def measure(out, rebuild, primary):
                self.assertEqual(primary, guard.FIVE)
                base = rebuild(out)
                freeze = dict(base, **guard.policy(), primary=primary, rg=control["rg"])
                self.assertNotIn("args", freeze)
                self.assertEqual(freeze["pairs"], 32)
                self.assertEqual(freeze["commands"]["lib"], ["--strict-fast", "-j1", "-c", "lib"])
                path = out / "cli-freeze.json"
                save(path, freeze)
                rows = load(BLOOD / "layout/results/apple", "cli.json")["rows"]
                for row in rows:
                    row["ns"] = dict(before=1000, after=1093 if row["task"] == "lib" else 700)
                result = guard.vote(rows, freeze["kernel_vote"], primary)
                save(out / "cli.json", dict(rows=rows, freeze=digest(path), result=result))
                return result

            with patch("review.tempfile.mkdtemp", return_value=str(evidence)), \
                    patch.object(process, "rebuild", return_value=control), \
                    patch.object(guard, "measure", side_effect=measure):
                result = guarded(d, ARCHIVE, d / "build/cgrep", None)
            self.assertEqual(result["decision"], "KEEP")
            self.assertIn("regression on lib", result["reasons"])
            with patch.object(process, "policy", return_value=policy), \
                    patch.object(guard, "replay_inputs"):
                self.assertEqual(guarded(d, ARCHIVE, None, evidence), result)
                record = load(evidence, "cli.json")
                record["result"]["decision"] = "PROMOTE"
                save(evidence / "cli.json", record)
                with self.assertRaisesRegex(ValueError, "incorrect decision"):
                    guarded(d, ARCHIVE, None, evidence)

    def test_same_comparison(self):
        old, new = load(PREVIOUS), load(ARCHIVE)
        for key in ("driver", "target", "compiler", "flags"):
            self.assertEqual(old[key], new[key])
        for key in ("tasks", "screen", "pairs", "min_speedup", "min_wins"):
            self.assertEqual(old["policy"][key], new["policy"][key])
        for name, sha in old["attempts"]["incumbent"]["inputs"].items():
            if name not in ("AdaptiveAgent.lean", "inputs.sha256", "run.clean"):
                self.assertEqual(new["attempts"]["incumbent"]["inputs"][name], sha)
        before, after = [load(d, "cli-freeze.json") for d in (PREVIOUS, ARCHIVE)]
        for k in ("args", "tasks", "pairs", "recipe", "source", "builder", "previous",
                  "protocol", "script", "stage", "rg"):
            self.assertEqual(before[k], after[k])
        self.assertEqual(before["binaries"]["before"], after["binaries"]["before"])

    def test_winning_source(self):
        run = load(ARCHIVE)
        freeze = load(ARCHIVE, "cli-freeze.json")
        self.assertEqual(decide(run)["decision"], "PROMOTE")
        self.assertEqual(load(ARCHIVE, "cli.json")["result"]["decision"], "PROMOTE")
        self.assertEqual(freeze["source"]["after"], digest(BLOOD / "cgrep.c"))
        self.assertEqual(freeze["finalist"], run["result"]["challenger"])
        self.assertEqual(run["attempts"][freeze["finalist"]]["inputs"]["adaptive.h"],
                         digest(HERE / "first_reverse.h"))

    def test_development_sources(self):
        # The pilot called the new function directly, before adding the
        # scoped binding that permits reusing the selector grammar.
        first = (HERE / "first.h").read_text()
        fast = first.replace("#define count_five five_compact\n", "").replace(
            "#undef count_five\n", "").replace("return count_five(", "return five_compact(")
        start = fast.index("    while (n - i >= 5)")
        end = fast.index("\n}", start)
        variants = {
            "control": (BLOOD / "adaptive/adaptive.h").read_text(),
            "brief": (BLOOD / "adaptive/brief.h").read_text(),
            "fast": fast,
            "skip": fast.replace("if (p[i] == key[0])", "if (!pending && p[i] == key[0])"),
            "simple": fast.replace("if (p[i] == key[0])", "if (1)").replace("j = 1;", "j = 0;"),
            "full": fast[:start] + "    return short_tail(p, n, key, 5, i, total, pending);" + fast[end:],
        }
        expected = json.loads((ARCHIVE / "pilot.jsonl").read_text().splitlines()[0])
        self.assertEqual({k: hashlib.sha256(v.encode()).hexdigest()
                          for k, v in variants.items()}, expected)
        for row in pilot(ARCHIVE):
            self.assertCountEqual(row["order"], list(variants))
            self.assertEqual(set(row["ns"]), set(variants))
            self.assertTrue(all(ns > 0 for ns in row["ns"].values()))

    def test_new_confirmation(self):
        run = load(ARCHIVE)
        dev = pilot(ARCHIVE)
        for task in run["policy"]["tasks"]:
            self.assertEqual(sum(r["task"] == task for r in dev), 11)
        known = dev + pilot(PREVIOUS) + run["screen"]
        new = load(ARCHIVE, "cli.json")["rows"]
        for folder in (EARLIER, PREVIOUS):
            earlier = load(folder)
            known += earlier["screen"] + earlier["confirmation"]
            old = load(folder, "cli.json")["rows"]
            for key in ("seed", "sha256"):
                self.assertTrue({r[key] for r in new}.isdisjoint(r[key] for r in old))
        self.assertTrue({r["seed"] for r in run["confirmation"]}.isdisjoint(
            r["seed"] for r in known))

    def test_every_proof_snapshot(self):
        run = load(ARCHIVE)
        with tempfile.TemporaryDirectory() as tmp:
            d = workspace(Path(tmp), False)
            policy = d / "adaptive/optimize.json"
            header = d / "adaptive/adaptive.h"
            for c, source in zip(run["order"], [BLOOD / "adaptive/adaptive.h",
                                                *(HERE / n for n in run["proposal_files"])]):
                shutil.copyfile(source, header)
                self.assertEqual(check_snapshot(policy, run, c), ("adaptive.h", digest(source)))
            header.write_bytes(header.read_bytes().replace(b"n - i >= 5", b"n - i >= 4"))
            with self.assertRaisesRegex(ValueError, "changed input: adaptive.h"):
                check_snapshot(policy, run, c)


def installed():
    freeze = load(ARCHIVE, "cli-freeze.json")
    src = BLOOD / "build/verified/source"
    checks = {
        src / "inputs.sha256": freeze["ledgers"]["after"],
        src.parent / "verified": freeze["receipts"]["after"],
        src / "adaptive.h": digest(HERE / "first_reverse.h"),
        BLOOD / "build/cgrep": freeze["binaries"]["after"],
    }
    for path, expected in checks.items():
        if digest(path) != expected:
            raise ValueError("different build from the recorded M4 trial: " + str(path))
    print("Matched the measured CLI, verified sources and receipt")


if __name__ == "__main__":
    if sys.argv[1:] == ["--installed"]:
        installed()
    else:
        unittest.main()
