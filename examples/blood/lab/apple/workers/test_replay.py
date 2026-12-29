"""The archived SHA-256 manifest is deliberately bypassed in these tests."""
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
from confirm import decision
from replay import ARCHIVE, RUNNER, artifacts, datasets, read, select
from screen import digest, save


class QueueVote(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name) / "results"
        shutil.copytree(ARCHIVE, self.root)
        self.info, self.name = select(self.root, RUNNER, False)
        self.hold = self.root / "holdout"
        self.freeze = read(self.hold / "freeze.json")
        self.sample = self.hold / (self.name + ".csv")

    def test_swap_binary(self):
        self.freeze["binaries"][self.name] = self.freeze["binaries"]["stock"]
        with self.assertRaisesRegex(ValueError, "changed finalist"):
            artifacts(self.root, self.info, self.name, self.freeze)

    def test_stale_source_with_new_hash(self):
        path = self.root / "candidate.sha256"
        shutil.copyfile(self.root / "production.sha256", path)
        self.freeze["proof"]["snapshot"]["source"] = digest(path)
        with self.assertRaisesRegex(ValueError, "unexpected source change"):
            artifacts(self.root, self.info, self.name, self.freeze)

    def test_retirement(self):
        self.freeze["stress"]["results"]["wait"]["early"] = 1
        with self.assertRaisesRegex(ValueError, "retirement"):
            artifacts(self.root, self.info, self.name, self.freeze)

    def test_seed_reuse(self):
        data = read(self.hold / "inputs.json")
        data["seeds"]["flat"] = data["seeds"]["wide"]
        save(self.hold / "inputs.json", data)
        save(self.hold / "seeds.json", data["seeds"])
        with self.assertRaisesRegex(ValueError, "reused seed"):
            datasets(self.root, self.info, False)

    def test_wrong_finalist(self):
        report = read(self.root / "screen.json")
        report["selected"] = "directories"
        save(self.root / "screen.json", report)
        with self.assertRaisesRegex(ValueError, "wrong finalist"):
            select(self.root, RUNNER, False)

    def test_bad_pairs(self):
        rows = self.sample.read_text().splitlines(keepends=True)
        for entries in [rows[:-1], rows + rows[-1:], rows[:2] + rows[1:2] + rows[3:]]:
            r = subprocess.run([RUNNER, "judge", "queue", "holdout"], text=True,
                               input="".join(entries), capture_output=True)
            self.assertNotEqual(r.returncode, 0)
            self.assertNotIn("PROMOTE", r.stdout)
            self.assertIn("sample", r.stderr)

    def test_cpu_veto(self):
        # Keep the same 96 elapsed wins. Change only candidate CPU usage.
        header, *lines = self.sample.read_text().splitlines()
        for cpu, expected in ((100, "PROMOTE"), (101, "KEEP")):
            with self.sample.open("w") as f:
                print(header, file=f)
                for line in lines:
                    row = line.split(",")
                    row[3:7] = ["120", "100", "100", str(cpu)]
                    print(",".join(row), file=f)
            result = decision(RUNNER, self.sample)
            self.assertEqual(result["policy"]["wins"], 96)
            self.assertEqual(result["decision"], expected)


if __name__ == "__main__":
    unittest.main()
