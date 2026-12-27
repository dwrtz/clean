#!/usr/bin/env python3
"""Show Clang's vectorization decisions and disassemble the measured vector objects."""
import json
from pathlib import Path
import subprocess
import tempfile

from check import CC, FLAGS, ROOT, UNITS, fingerprint, prepare, require, sources


def main():
    bodies = json.loads((ROOT/"evidence/report.json").read_text())["implementations"]
    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        prepare(d)
        code = sources()
        for u in UNITS:
            (d/"src/vec.c").write_bytes(code[u])
            obj = u+".o"
            p = subprocess.run([CC,*FLAGS,"-Rpass=loop-vectorize","-c","src/vec.c","-o",obj],
                               cwd=d, text=True, capture_output=True, check=True)
            digest = fingerprint(d/obj)
            require(digest == bodies[u]["object"], "binding", "object differs from recorded build")
            print(u, digest)
            print(p.stderr.strip())
            print(subprocess.check_output(["objdump","-dr","-M","intel",obj], cwd=d, text=True))


if __name__ == "__main__":
    main()
