"""Generate plain, reproducible source trees. Generation is outside every timed call."""
import hashlib
import random
from pathlib import Path

SHAPES = ("wide", "nested", "flat", "skew")
SCREEN_SEED = 0xA512FC
FILES = 1536


def directory(shape, i):
    if shape == "wide":
        return f"pkg-{i % 96}"
    if shape == "nested":
        return f"common/src/modules/m{i % 8}/d{i % 48}/parts/v{i % 144}"
    if shape == "flat":
        return ""
    if shape == "skew":
        return "main/heavy" if i % 4 else f"aux-{i // 4 % 32}"
    raise ValueError(shape)


def generate(shape, seed, root=None):
    """The digest commits to names and exact bytes, including the last LF."""
    rng = random.Random(seed)
    if root is not None:
        root.mkdir()
    records = {}
    for i in range(FILES):
        path = Path(directory(shape, i)) / f"unit {i:04}.src"
        name = f"{rng.getrandbits(40):010x}".encode()
        text = (b"    let x_" + name + b" = load_word(input, offset)  // " +
                b"a" * rng.randrange(12, 72) + b"\n")
        count = rng.randrange(10, 620)
        if i % 101 == 0:
            count *= 6
        row = rng.randrange(count)
        declaration = rng.choice((b"pub fn ", b"pub struct ", b"enum ", b"fn "))
        token = b"Lineage" if i % 9 == 0 else b"Source"
        tail = b"check(VM_MAX_BYTES)" if i % 53 == 0 else b"return result"
        data = (text * row + declaration + token + name + b" {\n" +
                text * (count-row) + tail + b"\n}" + rng.choice((b"\n", b"")))
        records[str(path)] = (len(data), hashlib.sha256(data).hexdigest())
        if root is not None:
            dest = root / path
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.write_bytes(data)
    return identify(records)


def identify(records):
    ledger = "".join(f"{records[name][1]}  {name}\n" for name in sorted(records))
    return dict(files=len(records), bytes=sum(r[0] for r in records.values()),
                sha256=hashlib.sha256(ledger.encode()).hexdigest())


def inspect(root):
    records = {}
    for p in root.rglob("*"):
        if p.is_symlink():
            raise ValueError("expected a plain tree")
        if p.is_file():
            records[str(p.relative_to(root))] = (p.stat().st_size, hashlib.sha256(p.read_bytes()).hexdigest())
    return identify(records)
