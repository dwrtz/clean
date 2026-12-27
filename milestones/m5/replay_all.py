#!/usr/bin/env python3
"""Recheck the three frozen searches. Reuse only the archived timing inputs."""
import argparse
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT=Path(__file__).resolve().parent


def replay(run):
    args=[sys.executable,"-B","m5.py","replay","evidence/"+run]
    p=subprocess.run(args,cwd=ROOT,text=True,capture_output=True)
    if p.returncode:
        raise RuntimeError(p.stdout+p.stderr)
    return run,p.stdout.splitlines()[-1]


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs",type=int,default=1,choices=(1,2,3))
    args=cli.parse_args()
    with ThreadPoolExecutor(args.jobs) as pool:
        for run,result in pool.map(replay,["01","02","03"]):
            print("PASS",run,result,flush=True)
