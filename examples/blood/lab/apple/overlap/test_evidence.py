"""Check individual obligations even after bypassing the aggregate manifest."""
import csv
import io
import shutil
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

sys.dont_write_bytecode = True
import evidence
import release
from race import RESULTS, capacity, decision, digest, read, save, select


class Evidence(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = Path(tmp.name) / "data"
        shutil.copytree(RESULTS, self.d)
        self.hold = self.d / "holdout"
        self.info, self.name = select(self.d, False)
        self.freeze = read(self.hold / "freeze.json")

    def test_screen_swap(self):
        data = read(self.d / "screen.json")
        data["selected"] = next(k for k in data["scores"] if k != self.name)
        save(self.d / "screen.json", data)
        with self.assertRaisesRegex(ValueError, "wrong screen winner"):
            select(self.d, False)

    def test_other_recipe(self):
        self.info["binaries"]["eager"] = self.info["binaries"]["burst"]
        with self.assertRaisesRegex(ValueError, "different C or recipe"):
            evidence.reconstruct(self.info)

    def test_other_unit(self):
        p = self.d / "proof/Claim/audit.txt"
        shutil.copyfile(self.d / "proof/Slots/audit.txt", p)
        with self.assertRaisesRegex(ValueError, "stale proof"):
            evidence.proof(self.d, self.info, self.name)

    def test_substitute_artifact(self):
        self.freeze["binaries"][self.name] = self.freeze["binaries"]["stock"]
        save(self.hold / "freeze.json", self.freeze)
        data = read(self.hold / "inputs.json")
        data["freeze"] = digest(self.hold / "freeze.json")
        save(self.hold / "inputs.json", data)
        with self.assertRaisesRegex(ValueError, "changed finalist"):
            evidence.review(self.d)

    def test_wrong_capacity(self):
        audit = read(self.d / "proof/capacity.json")
        audit["cases"][-1][1] = 5
        with self.assertRaisesRegex(ValueError, "lost or extra job"):
            capacity.validate(audit)

    def test_duplicate_job(self):
        audit = read(self.d / "proof/capacity.json")
        audit["cases"][-1][-1] += 1
        with self.assertRaisesRegex(ValueError, "lost or extra job"):
            capacity.validate(audit)

    def test_spent_seeds(self):
        data = read(self.hold / "inputs.json")
        data["seeds"]["wide"] = 2**62 + 31
        save(self.hold / "seeds.json", data["seeds"])
        save(self.hold / "inputs.json", data)
        with self.assertRaisesRegex(ValueError, "reused seed"):
            evidence.datasets(self.d, self.info, self.name)

    def test_promotion_veto(self):
        # Keep wall timings and output sizes intact. Double candidate CPU,
        # recompute the decision and issue an internally consistent manifest.
        path = self.hold / (self.name + ".csv")
        with path.open() as f:
            rows = list(csv.DictReader(f))
        with path.open("w") as f:
            writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
            writer.writeheader()
            for row in rows:
                row["candidate_cpu_us"] = 2 * int(row["base_cpu_us"])
                writer.writerow(row)
        result = decision(evidence.REPLAY, path)
        self.assertEqual(result["decision"], "KEEP")
        save(self.hold / "result.json", result)
        manifest = self.d / "manifest.sha256"
        prev = digest(manifest)
        manifest.write_text("".join(f"{digest(p)}  {p.relative_to(self.d)}\n"
                                   for p in sorted(self.d.rglob("*")) if p.is_file() and p != manifest))
        with self.assertRaisesRegex(ValueError, "unreviewed archive"):
            release.approved(self.d, prev)
        with self.assertRaisesRegex(ValueError, "promotion veto"):
            release.approved(self.d, digest(manifest))

    def test_changed_calls(self):
        import profile_io
        p = self.d / "profile/calls.csv"
        text = p.read_text()
        self.assertIn(",2388,", text)
        p.write_text(text.replace(",2388,", ",2387,", 1))
        with self.assertRaisesRegex(ValueError, "wrong call counts"), redirect_stdout(io.StringIO()):
            profile_io.report(p.parent, self.info, self.name)

    def test_gap_uses_public_inputs_only(self):
        before = evidence.gap(self.d, self.name)
        shutil.rmtree(self.hold)
        self.assertEqual(evidence.gap(self.d, self.name), before)
        times, fastest, eligible, overall = before
        self.assertEqual(eligible, 0.0)
        self.assertEqual(fastest, "batch4")
        self.assertAlmostEqual(overall, times[self.name] / times[fastest] - 1)


if __name__ == "__main__":
    unittest.main()
