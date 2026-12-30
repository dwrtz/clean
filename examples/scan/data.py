import random
import sys

phase, task, n, seed = sys.argv[1:]
r = random.Random(int(seed))
data = bytearray(r.randbytes(int(n)))
if phase == "confirmation":
    data[1::3] = bytes(10+(b%8) for b in data[1::3])
sys.stdout.buffer.write(data)
