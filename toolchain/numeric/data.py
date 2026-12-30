"""Little-endian shape followed by two dense inputs. Each job receives new bytes."""
import random
import struct
import sys

phase, task, size, seed = sys.argv[1:]
dims = list(map(int,task.split("x")))
head = struct.pack("<"+"H"*len(dims), *dims)
data = random.Random(int(seed)).randbytes(int(size)-len(head))
if phase=="confirmation":
    data = data.translate(bytes(0 if i<48 else 255 if i>=208 else i for i in range(256)))
sys.stdout.buffer.write(head+data)
