"""The first six bytes encode the three runtime dimensions."""
import random
import struct
import sys

phase, task, n, seed = sys.argv[1:]
m, p, k = {"skinny": (129, 7, 255), "square": (128, 128, 128),
           "wide": (39, 319, 113)}[task]
r = random.Random(int(seed))
data = r.randbytes(k*(m+p))
if phase == "confirmation":
    # Include both zero-heavy and saturated inputs.
    data = data.translate(bytes(0 if x < 64 else 255 if x >= 192 else x for x in range(256)))
sys.stdout.buffer.write(struct.pack("<HHH",m,p,k) + data)
