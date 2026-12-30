"""Negative evidence checks. No proof builds, corpus or new measurements."""
import sys
import subprocess
import tempfile
import shutil
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
import contest
import record
from recipes import BLOOD, RESULTS, digest, header, legacy, read, save


class RecordTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.d = self.root / "copy"
        shutil.copytree(RESULTS, self.d)
        self.info = read(self.d / "screen-freeze.json")
        self.name = read(self.d / "screen.json")["selected"]

    def test_threshold_retranslation(self):
        # The standalone proof test changes the same three comparisons.
        for arm in ("batch4", "direct4"):
            src = self.root / arm
            src.mkdir()
            shutil.copyfile(BLOOD / "tree.h", src / "tree.h")
            header(src, arm)
            tree = (src / "tree.h").read_text()
            lower = tree.replace("q->count>=TREE_THREADS", "q->count>=5")
            original = (src / "legacy.c").read_text()
            expected = original.replace("7ULL", "6ULL").replace("8ULL", "7ULL").replace("9ULL", "8ULL")
            self.assertNotEqual(expected, original)
            self.assertEqual(legacy(lower), expected)
            for changed in (tree.replace("--q->count;", "q->count-=2;"),
                            tree.replace("n<TREE_BATCH", "n<=TREE_BATCH"),
                            tree.replace("TREE_BATCH=4", "TREE_BATCH=5")):
                with self.assertRaisesRegex(ValueError, "unsupported claim loop"):
                    legacy(changed)

    def test_existing_export_survives(self):
        before = digest(self.d / "screen.json")
        result = subprocess.run([sys.executable, record.__file__, "--export", self.root / "unknown",
                                 "--dest", self.d], text=True, capture_output=True, timeout=15)
        self.assertEqual(result.returncode, 2)
        self.assertIn("unused --dest", result.stderr)
        self.assertEqual(before, digest(self.d / "screen.json"))

    def test_idle_guard(self):
        path = self.d / "load.txt"
        lines = path.read_text().splitlines()
        lines[2] = "CPU usage: 18.0% user, 2.0% sys, 80.0% idle"
        path.write_text("\n".join(lines) + "\n")
        with self.assertRaisesRegex(ValueError, "missing CPU samples"):
            record.preflight(path)

    def test_wrong_position_after_rehash(self):
        path = self.d / "matched.csv"
        rows = path.read_text().splitlines()
        rows[1], rows[2] = rows[2], rows[1]
        path.write_text("\n".join(rows) + "\n")
        result = read(self.d / "screen.json")
        result["sample"] = digest(path)
        save(self.d / "screen.json", result)
        with self.assertRaisesRegex(ValueError, "wrong order"):
            contest.select(self.d, False)

    def test_wrong_project_after_rehash(self):
        self.info["binaries"][self.name]["source"] = self.info["binaries"]["batch4"]["source"]
        with self.assertRaisesRegex(ValueError, "changed recipe"):
            record.reconstruct(self.d, self.info)

    def test_wrong_incumbent(self):
        path = self.d / "holdout/freeze.json"
        f = read(path)
        f["binaries"]["stock"] = self.info["binaries"]["stock"]["binary"]
        save(path, f)
        with self.assertRaisesRegex(ValueError, "changed frozen"):
            record.proofs(self.d, self.info, self.name)

    def test_leak_even_after_rehash(self):
        path = self.d / "proofs/mix/handles.json"
        data = read(path)
        data["cases"][2][7] -= 1
        save(path, data)
        freeze = self.d / "holdout/freeze.json"
        f = read(freeze)
        f["tests"]["mix"]["handles"] = digest(path)
        save(freeze, f)
        with self.assertRaisesRegex(ValueError, "descriptor imbalance"):
            record.proofs(self.d, self.info, self.name)

    def test_stale_audit(self):
        (self.d / "proofs/direct4/Legacy/audit.txt").write_text("no proof\n")
        with self.assertRaisesRegex(ValueError, "stale proof"):
            record.proofs(self.d, self.info, self.name)

    def test_seed_from_previous_experiment(self):
        seed_path = self.d / "holdout/seeds.json"
        seeds = read(seed_path)
        seeds["flat"] = 2**61
        save(seed_path, seeds)
        inputs = self.d / "holdout/inputs.json"
        data = read(inputs)
        data["seeds"] = seeds
        save(inputs, data)
        with self.assertRaisesRegex(ValueError, "reused seed"):
            record.datasets(self.d, self.info, self.name, False)

    def test_vote(self):
        result = self.d / "holdout/result.json"
        data = read(result)
        data["decision"] = "PROMOTE"
        save(result, data)
        with self.assertRaisesRegex(ValueError, "different promotion"):
            record.review(self.d)


if __name__ == "__main__":
    unittest.main()
