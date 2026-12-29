"""Replay decisions and detect stale evidence without timing any commands."""
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.dont_write_bytecode = True
from process import PAIRS, TASKS, TOOLS, policy, report, result
from stage import ARCHIVE, digest, finalist


def pairs():
    rows = []
    for task in TASKS:
        for i in range(PAIRS):
            n = len(rows)
            rows.append(dict(task=task, order=TOOLS if i % 2 else TOOLS[::-1], seed=n,
                             sha256=str(n), count=1, outputs=dict(before=1, after=1),
                             ns=dict(before=100, after=85)))
    return rows


class Votes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Standalone test runs may start from the promoted checkout.
        from stage import BLOOD
        if b'#include "router.h"' in (BLOOD / "cgrep.c").read_bytes():
            sys.path.insert(0, str(BLOOD / "compact"))
            from review import workspace
            temp = tempfile.TemporaryDirectory()
            cls.addClassCleanup(temp.cleanup)
            previous = workspace(Path(temp.name), True)
            for module in ("stage", "process"):
                switch = patch(module + ".BLOOD", previous)
                switch.start()
                cls.addClassCleanup(switch.stop)

    def test_both_votes_required(self):
        self.assertEqual(result(pairs(), "PROMOTE")["decision"], "PROMOTE")
        self.assertEqual(result(pairs(), "KEEP")["decision"], "KEEP")
        rows = pairs()
        for row in rows[:7]:
            row["ns"]["after"] = 101
        self.assertEqual(result(rows, "PROMOTE")["decision"], "KEEP")

    def test_missing_pair(self):
        with self.assertRaisesRegex(ValueError, "incomplete"):
            result(pairs()[:-1], "PROMOTE")

    def test_frozen_choice(self):
        run, name = finalist(ARCHIVE, False)
        selected, _ = policy(ARCHIVE, False)
        self.assertEqual(selected["finalist"], name)
        self.assertEqual(run["frozen"][name], run["attempts"][name]["artifact"])

    def test_fresh_confirmation(self):
        run, _ = finalist(ARCHIVE, False)
        previous = ARCHIVE.parents[2] / "five/results/apple"
        earlier = json.loads((previous / "run.json").read_text())
        pilot = [json.loads(s) for s in (ARCHIVE / "pilot.jsonl").read_text().splitlines()[1:]]
        self.assertEqual(len(pilot), 11 * len(run["policy"]["tasks"]))
        known = pilot + earlier["screen"] + earlier["confirmation"] + run["screen"]
        self.assertTrue({r["seed"] for r in run["confirmation"]}.isdisjoint(
            r["seed"] for r in known))
        old = json.loads((previous / "cli.json").read_text())["rows"]
        new = json.loads((ARCHIVE / "cli.json").read_text())["rows"]
        for key in ("seed", "sha256"):
            self.assertTrue({r[key] for r in new}.isdisjoint(r[key] for r in old))

    def test_stale_binary_identifier(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            shutil.copytree(ARCHIVE, folder, dirs_exist_ok=True)
            freeze = folder / "cli-freeze.json"
            old = json.loads(freeze.read_text())
            old["binaries"]["after"] = old["binaries"]["before"]
            freeze.write_text(json.dumps(old))
            with self.assertRaisesRegex(ValueError, "changed CLI inputs"):
                report(folder)

    def test_substitution_with_new_ledger(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            shutil.copytree(ARCHIVE, folder, dirs_exist_ok=True)
            path = folder / "run.json"
            run = json.loads(path.read_text())
            name = run["result"]["challenger"]
            record = run["attempts"][name]
            record["inputs"]["adaptive.h"] = record["snapshot"]["adaptive.h"] = \
                run["attempts"]["incumbent"]["inputs"]["adaptive.h"]
            path.write_text(json.dumps(run))
            (folder / "run.sha256").write_text(digest(path)+"  run.json\n")
            with self.assertRaisesRegex(ValueError, "changed candidate"):
                finalist(folder, False)


if __name__ == "__main__":
    unittest.main()
