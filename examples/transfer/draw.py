"""Owner-only draw of an unseen multi-lag signal program.

No optimization code is imported. Draw once into a new directory before
search. Run with --check to reconstruct all files from the published seed.
"""
import argparse
from pathlib import Path
import random
import secrets

INCLUDES = "#include <stddef.h>\n#include <stdint.h>\n\n"
HEAD = "static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {\n"


def make_project(seed):
    rng = random.Random(seed)
    lags = rng.sample(range(1,66),3)
    reach = max(lags)
    goal = ["open CLean.Scan", "", f"def requested : Spec := ⟨{reach}, ["]
    scalar = INCLUDES+HEAD+f"    const size_t end = n > {reach} ? n - {reach} : 0;\n"
    control = INCLUDES+HEAD+f"""    uint64_t sum[3] = {{0}}, peak[3] = {{0}};
    for (size_t i={reach}; i<n; i++) {{
        int sample = p[i];
"""
    for j,k in enumerate(lags):
        prev = reach-k
        key = f"(.load {reach}) (.load {prev})"
        expr = f".bin .sub (.bin .hi {key}) (.bin .lo {key})"
        goal.append(f"  ⟨.sum, {expr}⟩,")
        goal.append(f"  ⟨.maximum, {expr}⟩"+("," if j<2 else "]⟩"))
        old = f"i + {prev}" if prev else "i"
        scalar += f"""    {{
        size_t i = 0;
        uint64_t r0 = 0;
        uint64_t r1 = 0;
        for (; i < end; ++i) {{
            uint8_t v0 = p[i + {reach}];
            uint8_t v1 = p[{old}];
            uint8_t v2 = v0 > v1 ? v0 : v1;
            uint8_t v3 = v0 < v1 ? v0 : v1;
            uint8_t v4 = v2 - v3;
            r0 += v4;
            if (v4 > r1) r1 = v4;
        }}
        out[{2*j}] = r0;
        out[{2*j+1}] = r1;
    }}
"""
        control += f"""        int d{j} = sample - p[i-{k}];
        unsigned a{j} = d{j}<0 ? -d{j} : d{j};
        sum[{j}] += a{j};
        if (peak[{j}]<a{j}) peak[{j}] = a{j};
"""
    control += """    }
    for (int j=0; j<3; j++) {
        out[2*j] = sum[j];
        out[2*j+1] = peak[j];
    }
}
"""
    oracle = f"""static void oracle(const uint8_t *p, size_t n, uint64_t *out) {{
    const int lag[] = {{{', '.join(map(str,lags))}}};
    for (int k=0; k<3; ++k) {{
        uint64_t total = 0, max = 0;
        for (size_t i=n; i>{reach}; --i) {{
            unsigned distance = abs(p[i-1-lag[k]] - p[i-1]);
            total += distance;
            if (distance>max) max = distance;
        }}
        *out++ = total;
        *out++ = max;
    }}
}}
"""
    return {"scalar.h": scalar+"}\n", "Goal.lean":"\n".join(goal)+"\n", "control.h":control,
            "oracle.h":oracle, "seed.txt":str(seed)+"\n",
            "suite.json":'{"packet": 173, "chunk": 8192, "trace": 524311}\n',
            "data.py":'''import random
import sys

phase, task, n, seed = sys.argv[1:]
r = random.Random(int(seed))
n = int(n)
if phase == "screen":
    data = r.randbytes(n)
elif task == "packet":
    data = bytes(r.choice([0, 1, 254, 255]) for _ in range(n))
elif task == "chunk":
    # Repeated plateaus of different lengths.
    buf = bytearray()
    while len(buf)<n:
        buf.extend(r.randbytes(1)*r.randint(3,64))
    data = buf[:n]
else:
    # Periodic input with local noise.
    period = r.randrange(10,90)
    cycle = r.randbytes(period)
    data = bytes((cycle[i%period]+(b&7))&255 for i,b in enumerate(r.randbytes(n)))
sys.stdout.buffer.write(data)
'''}


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--check",action="store_true")
    args = ap.parse_args()
    dest = Path(__file__).resolve().parent/"lags"
    if args.check:
        for f,txt in make_project(int((dest/"seed.txt").read_text())).items():
            if txt.encode() != (dest/f).read_bytes():
                raise ValueError("draw changed: "+f)
    else:
        dest.mkdir()
        for f,txt in make_project(secrets.randbits(128)).items():
            (dest/f).write_text(txt)
