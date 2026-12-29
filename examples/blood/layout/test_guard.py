"""Check both directions of the cgrep regression veto and the archived evidence."""
import collections
import copy
import hashlib
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
import guard
import diagnose
import original
from review import ARCHIVE, PRIOR, read
from optimize import digest


def rows(primary):
    pairs = []
    for i in range(guard.PAIRS):
        for task in guard.TASKS:
            pairs.append(dict(task=task, seed=len(pairs), sha256=str(len(pairs)),
                              count=1, outputs=dict(before=1, after=1),
                              order=guard.TOOLS[::1 if i % 2 else -1],
                              ns=dict(before=1000, after=700 if task in primary else 1000)))
    return pairs


class Guard(unittest.TestCase):
    def test_both_directions(self):
        for primary, other in ((guard.SHORT, "frequent"), (guard.FIVE, "lib")):
            data = rows(primary)
            self.assertEqual(guard.vote(data, "PROMOTE", primary)["decision"], "PROMOTE")
            self.assertEqual(guard.vote(data, "KEEP", primary)["decision"], "KEEP")
            for r in data:
                if r["task"] == other:
                    r["ns"]["after"] = 1093
            result = guard.vote(data, "PROMOTE", primary)
            self.assertEqual(result["decision"], "KEEP")
            self.assertIn("regression on " + other, result["reasons"])

    def test_uncertain_even_with_flat_medians(self):
        data = rows(guard.SHORT)
        for r in [r for r in data if r["task"] == "sparse"][:11]:
            r["ns"]["after"] = 1040
        vote = guard.vote(data, "PROMOTE", guard.SHORT)
        self.assertEqual(vote["ratios"]["sparse"], 1)
        self.assertEqual(vote["decision"], "KEEP")
        self.assertEqual(vote["reasons"], ["uncertain protection on sparse"])

    def test_bad_evidence(self):
        data = rows(guard.SHORT)
        for key in ("sha256", "order", "seed", "outputs", "ns"):
            bad = copy.deepcopy(data)
            bad[0][key] = {} if key in ("outputs", "ns") else bad[len(guard.TASKS)][key]
            with self.assertRaises(ValueError, msg=key):
                guard.vote(bad, "PROMOTE", guard.SHORT)
        with self.assertRaises(ValueError):
            guard.vote(data[:-1], "PROMOTE", guard.SHORT)


class Evidence(unittest.TestCase):
    def test_cli_ledgers(self):
        freeze = read(ARCHIVE / "cli-freeze.json")
        run = read(ARCHIVE / "run.json")
        ledgers = {}
        for role in guard.TOOLS:
            path = ARCHIVE / (role + ".sha256")
            self.assertEqual(digest(path), freeze["ledgers"][role])
            ledgers[role] = {name: sha for sha, name in map(str.split, path.read_text().splitlines())}
            self.assertEqual(ledgers[role].pop("cgrep.c"), freeze["source"][role])
        self.assertEqual(freeze["binaries"]["before"], read(PRIOR)["binaries"]["after"])
        self.assertEqual(freeze["generated"]["before"], freeze["generated"]["after"])
        for name, sha in run["attempts"][freeze["finalist"]]["snapshot"].items():
            if name not in ("inputs.sha256", "test.c", "bench.h", "first_reverse.h"):
                self.assertEqual(ledgers["after"][name], sha)
        self.assertEqual(ledgers["before"].items() - ledgers["after"].items(), set())
        self.assertEqual(set(ledgers["after"]) - set(ledgers["before"]),
                         {"packed.h", "PackedSource.lean", "PackedImports.lean",
                          "PackedProof.lean", "PackedAgent.lean"})

    def test_placement(self):
        data = read(ARCHIVE / "layout.json")
        fixed = read(ARCHIVE / "original.json")
        self.assertEqual(data["script"], digest(Path(diagnose.__file__)))
        self.assertEqual(fixed["script"], digest(Path(original.__file__)))
        self.assertEqual(fixed["layout"], digest(ARCHIVE / "layout.json"))
        control = read(PRIOR)["binaries"]
        self.assertEqual(data["binaries"]["previous"], control["before"])
        self.assertEqual(data["binaries"]["compact"], control["after"])
        for pad in diagnose.PADS:
            self.assertEqual(int(data["pc"]["pad" + str(pad)], 16),
                             int(data["pc"]["compact"], 16) + pad)
        for case in (data, fixed):
            self.assertEqual(len(case["rows"]), diagnose.ROUNDS)
            for r in case["rows"]:
                self.assertCountEqual(r["order"], list(data["pc"]))
                self.assertEqual(set(r["ns"]), set(data["pc"]))
                self.assertGreater(min(r["ns"].values()), 0)
            for column in zip(*(r["order"] for r in case["rows"])):
                self.assertEqual(set(collections.Counter(column).values()), {3})
        for row in data["rows"]:
            payload = diagnose.packages(row["seed"])
            self.assertEqual(hashlib.sha256(payload).hexdigest(), row["sha256"])
            self.assertEqual(sum(b"lib" in s for s in payload.split(b"\n")), row["count"])

    def test_fresh_files(self):
        cli = read(ARCHIVE / "cli.json")["rows"]
        known = read(ARCHIVE / "layout.json")["rows"].copy()
        for prior in ("five", "adaptive", "compact"):
            known.extend(read(diagnose.BLOOD / prior / "results/apple/cli.json")["rows"])
        for key in ("sha256", "seed"):
            self.assertTrue({r[key] for r in cli}.isdisjoint(r[key] for r in known))
        run = read(ARCHIVE / "run.json")
        self.assertTrue({r["seed"] for r in cli}.isdisjoint(
            r["seed"] for r in run["screen"] + run["confirmation"]))


if __name__ == "__main__":
    unittest.main()
