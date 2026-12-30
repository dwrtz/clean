"""Tamper with copies of the released build. Leave the real link and evidence alone."""
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
import release
from race import HERE, RESULTS, digest, read, save


class Installed(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pin = (HERE / "approved.sha256").read_text().strip()
        cls.info, cls.name = release.approved(RESULTS, cls.pin)
        cls.live = release.managed_root(release.LINK)
        release.verify(cls.live, cls.info, cls.name, cls.pin)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "copy"
        shutil.copytree(self.live, self.root)

    def check_copy(self):
        # Issue a new local receipt for the edited copy. These attacks
        # must fail against the independently reviewed artifacts.
        save(self.root / "build/approval.json", release.receipt(self.root, self.pin, self.name))
        release.verify(self.root, self.info, self.name, self.pin)

    def test_rehashed_candidate(self):
        src = self.root / "src"
        c = src / "claim.c"
        ledger = src / "inputs.sha256"
        project = src / "run.clean"
        old, before = digest(c), digest(ledger)
        c.write_text(c.read_text().replace("active < 4ULL", "active <= 4ULL"))
        self.assertNotEqual(old, digest(c))
        ledger.write_text(ledger.read_text().replace(old, digest(c)))
        project.write_text(project.read_text().replace(before, digest(ledger)))
        with self.assertRaisesRegex(ValueError, "different candidate inputs"):
            self.check_copy()

    def test_old_executable(self):
        shutil.copyfile(release.BUILD / "cgrep", self.root / "build/cgrep")
        with self.assertRaisesRegex(ValueError, "different verified CLI"):
            self.check_copy()

    def test_replacement_log(self):
        log = self.root / "proof.txt"
        log.write_text("superseded\n")
        proof = read(self.root / "proof.json")
        proof["log"] = digest(log)
        save(self.root / "proof.json", proof)
        with self.assertRaisesRegex(ValueError, "stale M4 build"):
            self.check_copy()

    def test_unrelated_link(self):
        link = self.root.parent / "m4"
        link.symlink_to("copy/build")
        with self.assertRaisesRegex(ValueError, "unmanaged M4 link"):
            release.managed_root(link)
        self.assertTrue(link.is_symlink())


if __name__ == "__main__":
    unittest.main()
