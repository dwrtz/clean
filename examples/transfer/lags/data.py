import random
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
