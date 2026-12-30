"""Reject substitutions even without relying on the top-level archive digest."""
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
import review
from trial import ARCHIVE, CONTROL, digest, read, save, select


class Evidence(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "data"
        shutil.copytree(ARCHIVE, self.root)
        self.hold = self.root / "holdout"
        self.info, self.name = select(self.root, False)
        self.freeze = read(self.hold / "freeze.json")

    def test_control_cannot_advance(self):
        result = read(self.root / "screen.json")
        result["selected"] = CONTROL
        save(self.root / "screen.json", result)
        with self.assertRaisesRegex(ValueError, "wrong screen winner"):
            select(self.root, False)

    def test_missing_prototype(self):
        path = self.root / "exploration/inventory.json"
        data = read(path)
        del data["dup"]["binary"]
        save(path, data)
        with self.assertRaisesRegex(ValueError, "changed binary inventory"):
            review.pilot.replay(self.root)

    def test_substitute_version(self):
        # Change both the proposed C and its ledger by swapping builds.
        self.info["binaries"]["batch"] = self.info["binaries"]["direct"]
        with self.assertRaisesRegex(ValueError, "different C or recipe"):
            review.reconstruct(self.root, self.info)

    def test_stale_contract(self):
        path = self.root / "proof/run.clean"
        text = path.read_text()
        changed = "\n".join(s for s in text.splitlines() if not s.endswith(" Slots.lean")) + "\n"
        self.assertNotEqual(changed, text)
        path.write_text(changed)
        with self.assertRaisesRegex(ValueError, "stale proof"):
            review.proof(self.root, self.info, self.name, self.freeze)

    def test_wrong_audit(self):
        p = self.root / "proof/slots-audit.txt"
        p.write_bytes((p.parent / "queue-audit.txt").read_bytes())
        with self.assertRaisesRegex(ValueError, "stale proof"):
            review.proof(self.root, self.info, self.name, self.freeze)

    def test_seeds_disjoint(self):
        data = read(self.hold / "inputs.json")
        data["seeds"]["wide"] = 2**63 + 127
        save(self.hold / "seeds.json", data["seeds"])
        save(self.hold / "inputs.json", data)
        with self.assertRaisesRegex(ValueError, "seed reuse"):
            review.datasets(self.root, self.info, self.name, False)

    def test_rewritten_decision(self):
        src = self.hold / "result.json"
        result = read(src)
        result["decision"] = "PROMOTE" if result["decision"] == "KEEP" else "KEEP"
        save(src, result)
        with self.assertRaisesRegex(ValueError, "different decision"):
            review.review(self.root)

    def test_changed_trial(self):
        self.freeze["binaries"][self.name] = self.freeze["binaries"]["stock"]
        save(self.hold / "freeze.json", self.freeze)
        data = read(self.hold / "inputs.json")
        data["freeze"] = digest(self.hold / "freeze.json")
        save(self.hold / "inputs.json", data)
        with self.assertRaisesRegex(ValueError, "changed finalist"):
            review.review(self.root)


if __name__ == "__main__":
    unittest.main()
