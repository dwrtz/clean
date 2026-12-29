"""Exercise the production decision without generating or timing holdout files."""
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
from confirm import BLOOD, HERE, PAIRS, TASKS, TOOLS, decision, digest


class ArchivedTrial(unittest.TestCase):
    def test_sources_match_frozen_experiment(self):
        archive = HERE / "results/apple"
        run = json.loads((archive / "run.json").read_text())
        frozen = json.loads((archive / "cli-freeze.json").read_text())
        self.assertEqual(run["proposal_files"], run["policy"]["targets"]["apple-silicon"]["proposals"])
        for index, header in enumerate(run["proposal_files"], 1):
            proposal = run["attempts"][f"c{index}"]
            self.assertEqual(digest(HERE / header), proposal["snapshot"]["five_neon.h"])
        with tempfile.TemporaryDirectory() as work:
            trial = Path(work) / "cgrep.c"
            shutil.copyfile(BLOOD / "cgrep.c", trial)
            # Recover the exact historical control before applying this trial.
            subprocess.run(["patch", "-s", "-R", "-F", "0", trial], check=True,
                           input=(BLOOD / "adaptive/dispatch.patch").read_bytes())
            self.assertEqual(digest(trial), frozen["source"]["before"])
            subprocess.run(["patch", "-s", "-F", "0", trial], check=True,
                           input=(HERE / "dispatch.patch").read_bytes())
            self.assertEqual(digest(trial), frozen["source"]["after"])


class Confirmation(unittest.TestCase):
    def setUp(self):
        self.rows = []
        for task in TASKS:
            for i in range(PAIRS):
                n = len(self.rows)
                self.rows.append(dict(task=task, seed=n, sha256=str(n),
                                      order=TOOLS if i % 2 else TOOLS[::-1],
                                      ns=dict(before=100, after=90), count=1,
                                      outputs=dict(before=1, after=1)))

    def test_promotion(self):
        self.assertEqual(decision(self.rows)["decision"], "PROMOTE")

    def test_regression(self):
        for row in self.rows[:PAIRS//2+1]:
            row["ns"]["after"] = 101
        result = decision(self.rows)
        self.assertGreater(result["speedup"], 1.02)
        self.assertGreater(result["wins"], .70 * len(self.rows))
        self.assertEqual(result["decision"], "KEEP")

    def test_insufficient_wins(self):
        for row in self.rows[::3]:
            row["ns"]["after"] = 101
        result = decision(self.rows)
        self.assertGreater(min(result["ratios"].values()), 1.02)
        self.assertEqual(result["decision"], "KEEP")

    def test_insufficient_gain(self):
        for row in self.rows:
            row["ns"]["after"] = 99
        self.assertEqual(decision(self.rows)["decision"], "KEEP")

    def test_incomplete(self):
        with self.assertRaisesRegex(ValueError, "incomplete"):
            decision(self.rows[:-1])

    def test_reused_files(self):
        self.rows[0]["sha256"] = self.rows[1]["sha256"]
        with self.assertRaisesRegex(ValueError, "reused file"):
            decision(self.rows)

    def test_parity(self):
        self.rows[-1]["outputs"]["after"] = 0
        with self.assertRaisesRegex(ValueError, "parity"):
            decision(self.rows)


if __name__ == "__main__":
    unittest.main()
