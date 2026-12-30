"""Screen noisy full-range buffers. Confirm on restricted and clipped scenes."""
import random
import sys

phase, task, n, seed = sys.argv[1:]
r = random.Random(int(seed))
n = int(n)
if phase == "screen":
    data = r.randbytes(n)
elif task == "row":
    data = bytes(r.choice([0, 15, 16, 17, 234, 235, 236, 255]) for _ in range(n))
elif task == "preview":
    table = bytes(16 + i*219//255 for i in range(256))
    data = r.randbytes(n).translate(table)
else:
    # Long smooth regions with occasional super-white or sub-black bars.
    x0 = r.randrange(1920)
    rows = [bytes(min(255,max(0,(x+x0)%1920//7 - 10 + dy))
                  for x in range(1920)) for dy in range(-8,9)]
    data = b"".join(r.choice(rows) for _ in range(1080))
sys.stdout.buffer.write(data)
