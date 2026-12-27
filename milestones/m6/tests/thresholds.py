"""Change only the C threshold. Reuse the proof script and locked contract verbatim."""
from pathlib import Path
from hashlib import sha256
import json
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT/"projects/hybrid"
THRESHOLDS = [1, 4, 8, 16, 32, 64, 128]


def run():
    src = (BASE/"unit.c").read_bytes()
    if src.count(b"n <= 8") != 1:
        raise ValueError("missing unique threshold")
    proof = sha256((BASE/"Proof.lean").read_bytes()).hexdigest()
    lock = sha256((BASE/"contract.lock").read_bytes()).hexdigest()
    authority = sha256((ROOT/"authority.json").read_bytes()).hexdigest()
    results = {}
    with TemporaryDirectory() as path:
        d = Path(path)
        shutil.copytree(BASE,d/"hybrid")
        for threshold in THRESHOLDS:
            variant = src.replace(b"n <= 8", f"n <= {threshold}".encode())
            (d/"hybrid/unit.c").write_bytes(variant)
            out = d/str(threshold)
            subprocess.run([sys.executable,"-B",ROOT/"clv.py","verify",d/"hybrid","--out",out],
                           check=True,stdout=subprocess.PIPE)
            r = json.loads((out/"receipt.json").read_bytes())
            if (r["verifier"] != authority or r["contract"] != lock or
                r["inputs"]["Proof.lean"] != proof or r["attempts"][0]["status"] != "accepted"):
                raise ValueError("expected unchanged proof, verifier and contract")
            results[threshold] = dict(source=r["inputs"]["unit.c"],object=r["artifacts"]["unit.o"],
                                      theorem_file=r["artifacts"]["Checked.lean"])
    return dict(verified=results,proof=proof,contract=lock,verifier=authority)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
