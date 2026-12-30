"""Compare native register-blocked binary32 with integer round-to-even, including ties."""
import os
from pathlib import Path
import random
import struct
import subprocess
import tempfile

from kernel import Spec, Schedule, generate, parse_plan, parse_scalar, FLAGS, check

DRIVER = """
#include <stdio.h>
#include <fenv.h>
#include "kernel.h"
int main(void) {
    float a[96], b[96*19], out[19];
    const size_t s[] = {96,19};
    if (fegetround()!=FE_TONEAREST) return 2;
    for (size_t k = 1; k <= 96; ++k) {
        const size_t d[] = {1,19,k};
        if (fread(a,sizeof(float),k,stdin)!=k ||
            fread(b,sizeof(float),k*19,stdin)!=k*19) return 1;
        compute(d,s,a,b,out);
        if (fwrite(out,sizeof(float),19,stdout)!=19) return 1;
    }
    return 0;
}
"""


def scaled(bits):
    x, = struct.unpack("<f",struct.pack("<I",bits))
    n,d = x.as_integer_ratio()
    return (n<<149)//d


def nearest(exact):
    step = 1 << max(149,abs(exact).bit_length()-24)
    q,r = divmod(abs(exact),step)
    up = 2*r>step or (2*r==step and q%2)
    return (-1 if exact<0 else 1)*(q+int(up))*step,step


def samples():
    rng = random.Random(341)
    def word():
        return (rng.randrange(166)<<23) | (rng.getrandbits(32)&0x807fffff)
    data = bytearray()
    values = []
    for k in range(1,97):
        a = [word() for _ in range(k)]
        b = [word() for _ in range(k*19)]
        if k<=7:
            a = [0x3f800000]*k
            for i in range(k):
                # Exact ties at even/odd significands and cancellation.
                b[i*19:i*19+3] = ([0x3f800000,0x3f800001,0xbf800000] if i==0 else
                                  [0x33800000,0x33800000,0x3f800000])
        if k==8:
            a = [0x3f000000]*k
            b = [1,3,0x80000001,0x80000003]*38
        data.extend(struct.pack("<"+"I"*(20*k),*a,*b))
        for j in range(19):
            acc = exact = budget = 0
            for i,x in enumerate(a):
                term = scaled(x)*scaled(b[i*19+j])
                exact += term
                prod,u = nearest(term)
                acc,v = nearest(acc+prod)
                budget += u+v
            check(2*abs(acc-exact)<=budget,"forward error bound")
            values.append(acc)
    return data,values


def main():
    s = Spec("binary32",(0,),1,(),2,((0,1,False),(2,0,False)),((2,2,False),(1,0,False)))
    data,values = samples()
    plans = [Schedule(()),parse_plan(s,"tile=16x7+pack+reg=8+neon+pipe")]
    outputs = []
    with tempfile.TemporaryDirectory() as t:
        path = Path(t)
        (path/"compare.c").write_text(DRIVER)
        for header in generate(s,plans):
            if not outputs:
                check(parse_scalar(header.decode())==s,"binary32 reader")
            (path/"kernel.h").write_bytes(header)
            subprocess.run([os.environ.get("CC","clang"),*FLAGS,"-mcpu=native","-fno-fast-math",
                            "-ffp-contract=off","compare.c","-o","compare"],cwd=t,check=True)
            out = subprocess.check_output(["./compare"],cwd=t,input=data)
            outputs.append(out)
            check([scaled(b) << 149 for b, in struct.iter_unpack("<I",out)]==values,
                  "native result disagrees with integer rounding")
    check(outputs[0]==outputs[1],"binary32 bit patterns disagree")
    print(len(values),"binary32 reductions matched the exact rounding model and error bound")


if __name__=="__main__":
    main()
