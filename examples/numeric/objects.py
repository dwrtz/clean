"""Smoke test the selected headers alone with the recorded compiler flags."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def inspect(name, dest):
    job = HERE/"evidence"/name
    decision = json.loads((job/"decision.json").read_text())
    run = json.loads((job/"run.json").read_text())
    selected = decision["selected"]
    header = job/selected/"kernel.h"
    data = header.read_bytes()
    if not (hashlib.sha256(data).hexdigest()==decision["header"]==
            run["attempts"][selected]["inputs"]["kernel.h"]):
        raise ValueError("stale selected header")
    sig = data.decode().split("static inline void compute(")[1].split(") {")[0]
    wrapper = '#include "kernel.h"\nvoid run('+sig+') { compute(d,s,a,b,out); }\n'
    flags = [os.getenv("CC","clang"), *run["flags"], "-I"+str(header.parent), "-x","c","-"]
    for option,path in [("-S","run.s"),("-c","run.o")]:
        subprocess.run([*flags,option,"-o",path],input=wrapper,text=True,check=True,cwd=dest)
    undefined = subprocess.check_output(["nm","-u","run.o"],cwd=dest,text=True)
    if "lean" in undefined.lower():
        raise ValueError("unexpected Lean dependency")
    asm = (dest/"run.s").read_text()
    if "float *restrict out" in sig and re.search(r"\b(?:fmla|fmls|fmadd|fmsub|fnmadd|fnmsub)\b",asm):
        raise ValueError("unexpected contraction in "+name)
    print(name,selected,"imports",", ".join(undefined.split()) or "none")


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        for name in ("matrix","convolution","fir","tensor","distances","stencil"):
            inspect(name,Path(tmp))
