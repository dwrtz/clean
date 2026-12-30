#!/usr/bin/env python3
"""Independent output checks on data separate from both timing phases."""
import argparse
import os
import random
import re
import struct
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent

MAIN = r'''
#include <stdio.h>
#include <stdint.h>
#include <stddef.h>
#include "selected.h"
int main(void) {
    uint8_t bytes[8192];
    uint32_t len;
    while (fread(&len, sizeof len, 1, stdin)) {
        if (len > sizeof bytes || fread(bytes, 1, len, stdin) != len) return 2;
        uint64_t out[COUNT];
        scan(bytes, len, out);
        for (int i=0; i<COUNT; ++i) printf("%llu ",(unsigned long long)out[i]);
        putchar('\n');
    }
    return ferror(stdin);
}
'''


def check_native(project, cases, expected, extra):
    inputs = b"".join(struct.pack("<I",len(data))+data for data in cases)
    headers = [project/f for f in ["scalar.h","control.h","oracle.h"]]+extra
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder/"runner.c").write_text(MAIN)
        for header in headers:
            src = header.read_text()
            if header.name == "oracle.h":
                src = src.replace("void oracle(","void scan(")
            (folder/"selected.h").write_text(src)
            subprocess.run([os.environ.get("CC","clang"),"-std=c17","-Wall","-Wextra","-Werror",
                            "-O3","-mcpu=native",f"-DCOUNT={len(expected[0])}","runner.c","-o","test"],
                           cwd=folder,check=True)
            data = subprocess.check_output(["./test"],cwd=folder,input=inputs)
            actual = [tuple(map(int,row.split())) for row in data.splitlines()]
            if actual != expected:
                idx = next(i for i in range(len(expected)) if actual[i]!=expected[i])
                raise ValueError((header,idx,actual[idx],expected[idx]))
    print(project.name,len(cases),"inputs x",len(headers),"headers match",flush=True)


def words():
    cases = [b"",bytes(range(256)),b"\x00 \xff\n", b" " * 128, b"x"*8192]
    r = random.Random(1751)
    for k in [1,2,15,16,17,31,32,33,63,64,65,127,128,129,4095,4096,4097]:
        cases.extend([r.randbytes(k), b"a"*(k-1)+b"\r\n\v\tx", b" "*(k-1)+b"\x00z"])
    expected = []
    for data in cases:
        row = subprocess.check_output(["/usr/bin/wc","-lw"],env={"LC_ALL":"C"},input=data)
        expected.append(tuple(map(int,row.split())))
    return cases,expected


def luma():
    r = random.Random(9173)
    frames = [bytes([i])*256 for i in range(256)]
    frames.extend([bytes(range(256))]+[r.randbytes(256) for _ in range(31)])
    yuv = b"".join(frame+b"\x80"*512 for frame in frames)
    raw = subprocess.check_output(["ffmpeg","-nostdin","-v","error","-f","rawvideo",
            "-pix_fmt","yuv444p","-s","16x16","-i","pipe:0","-vf",
            "signalstats=stat=brng,metadata=print:file=-","-f","null","-"],input=yuv)
    expected = []
    for frame in raw.decode().split("frame:")[1:]:
        fields = dict(re.findall(r"lavfi\.signalstats\.(\w+)=(\S+)",frame))
        # For 256 pixels the printed means recover integral totals by rounding.
        expected.append((int(fields["YMIN"]),int(fields["YMAX"]),round(float(fields["YAVG"])*256),
                         round(float(fields["BRNG"])*256)))
    if len(frames)!=len(expected):
        raise ValueError("missing FFmpeg results")
    return frames,expected


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--words",nargs="*",default=[],type=Path)
    parser.add_argument("--luma",nargs="*",default=[],type=Path)
    args = parser.parse_args()
    check_native(ROOT/"words",*words(),args.words)
    check_native(ROOT/"luma",*luma(),args.luma)
