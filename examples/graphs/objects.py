"""Check the standalone public headers without the benchmark or the proof library."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

from owners import HERE, PROJECTS, opt
from report import read


def inspect(name,key,run,dest):
    location=HERE/"evidence"/name/key
    data=run["attempts"][key]
    opt.check(data["verified"] and opt.digest(location/"kernel.h")==data["inputs"]["kernel.h"],
              "missing verified header")
    if name=="distances":
        wrapper=("void call(const size_t *d,const size_t *s,const uint8_t *a,const uint8_t *b,"
                 "uint32_t *out) { compute(d,s,a,b,out); }")
    else:
        wrapper="void call(const CleanView *v,float *out) { compute(v,out); }"
    source='#include "kernel.h"\n'+wrapper+'\n'
    flags=[os.environ.get("CC","clang"),*run["flags"],"-I"+str(location),"-x","c","-"]
    for option,target in [("-c","call.o"),("-S","call.s")]:
        subprocess.run([*flags,option,"-o",target],cwd=dest,input=source,text=True,check=True)
    undefined=subprocess.check_output(["nm","-u","call.o"],cwd=dest,text=True)
    opt.check("lean" not in undefined.lower(),"unexpected proof dependency")
    assembly=(dest/"call.s").read_text()
    opt.check(not re.search(r"\b(?:fmla|fmls|fmadd|fmsub|fnmadd|fnmsub)\b",assembly),
              "unexpected fused update")
    print(name,key,"imports",", ".join(undefined.split()) or "none")


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        for name in PROJECTS:
            run=read(HERE/"evidence"/name/"run.json")
            for key in run["proof_order"]:
                if run["attempts"][key]["verified"]:
                    inspect(name,key,run,Path(tmp))
