#!/usr/bin/env python3
"""Independently rebuild each archived experiment. Does not run new timings."""
from pathlib import Path
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
import argparse

ROOT=Path(__file__).resolve().parent


def replay(pair):
    folder,index=pair
    p=subprocess.run([sys.executable,"-B","m4.py","replay","evidence/"+index],
                     cwd=folder,capture_output=True,text=True)
    if p.returncode:
        raise RuntimeError(p.stdout+p.stderr)
    return ("calibration" if folder!=ROOT else "final"), index, p.stdout.splitlines()[-1]


if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--jobs",type=int,default=1,choices=(1,2,3))
    options=a.parse_args()
    pairs=[(path,i) for path in [ROOT,ROOT/"calibration_runs"] for i in ["01","02","03"]]
    with ThreadPoolExecutor(options.jobs) as pool:
        for label,index,line in pool.map(replay,pairs):
            print("PASS",label,index,line,flush=True)
