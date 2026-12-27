"""Check the actual ELF object code of cm_lookup on the pinned x86-64 target."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[1]
BUILDS={"m15":"epoch/epoch_map.o","m16":"incremental/incremental_map.o",
        "m17":"segmented/segmented_map.o","standard":"delayed/delayed_map.o",
        "fast":"delayed/fast.o","smooth":"delayed/smooth.o"}


def read_code(obj,tmp):
    output=subprocess.check_output(["nm","-S","--defined-only",obj],text=True)
    (start,size),=re.findall(r"^([0-9a-f]+) ([0-9a-f]+) T cm_lookup$",output,re.MULTILINE)
    lo=int(start,16)
    hi=lo+int(size,16)
    rel=subprocess.check_output(["objdump","-r","-j",".text",obj],text=True)
    offsets=[int(x,16) for x in re.findall(r"^([0-9a-f]+)\s+R_",rel,re.MULTILINE)]
    if not offsets or any(lo<=x<hi for x in offsets):
        raise ValueError("missing relocation table or relocated cm_lookup")
    out=tmp/"code"
    subprocess.run(["objcopy","--only-section=.text","-O","binary",obj,out],check=True)
    raw=out.read_bytes()
    if not 0<=lo<hi<=len(raw):
        raise ValueError("function outside text section")
    return raw[lo:hi]


def verify():
    with TemporaryDirectory() as path:
        code={k:read_code(ROOT/"evidence"/f,Path(path)) for k,f in BUILDS.items()}
    if any(code[k]!=code["m15"] for k in ("standard","fast","smooth")):
        raise ValueError("M18 manual lookup instructions changed")
    if code["m17"]==code["m15"]:
        raise ValueError("negative control did not distinguish segmented addressing")
    return dict(status="pass",symbol="cm_lookup",builds={k:dict(size=len(v),
        sha256=hashlib.sha256(v).hexdigest(),matches_m15=v==code["m15"]) for k,v in code.items()})


if __name__=="__main__":
    print(json.dumps(verify(),sort_keys=True))
