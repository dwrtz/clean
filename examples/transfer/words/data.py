"""Training uses independent characters. Confirmation includes runs and binary data."""
import random
import sys

phase, task, n, seed = sys.argv[1:]
r = random.Random(int(seed))
n = int(n)
source = r.randbytes(n)
if phase == "screen":
    alphabet = b"abcdefghijklmno   \n\t"
    data = source.translate(bytes(alphabet[i%len(alphabet)] for i in range(256)))
elif task == "snippet":
    data = b"\v" + b"\n\r".join([source[:15], b"\t"*16, source[2:]])[:n-1]
elif task == "page":
    data = bytearray(source)
    for i in range(0,n-45,64):
        data[i+15:i+33] = b" \r\n\v\t\f"*3
else:
    tokens = [r.randbytes(r.randint(1,48)) for _ in range(128)]
    breaks = [b"\n", b"\r\n", b"\t", b" ", b" "*r.randint(32,120)]
    stream = bytearray()
    while len(stream) < n:
        stream.extend(r.choice(tokens))
        stream.extend(r.choice(breaks))
    data = stream[:n]
sys.stdout.buffer.write(data)
