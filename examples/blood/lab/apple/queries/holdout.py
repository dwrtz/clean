"""Evaluator-owned. No files or random seed are created at search time."""
import random


def generate(dst, seed):
    r = random.Random(seed)
    # Include sparse starts, a very common key, repeated partially
    # overlapping literals and long lines. Leave an unterminated suffix.
    for family in ("sparse", "dense", "repeat", "long"):
        with (dst / (family + ".txt")).open("xb") as f:
            while f.tell() < 12 << 20:
                pad = b"x" * r.randrange(256)
                if family == "sparse":
                    line = r.choice((b"Service: api", b"Service: bot", b"q"*12)) + pad
                    line += r.choice((b"done", b"pending", b"unknown", b"no"))
                elif family == "dense":
                    line = r.choice((b"Heading: ", b"Heading: ", b"Nothing: ")) + pad
                elif family == "repeat":
                    line = b"ab" * r.randrange(3, 8) + pad + r.choice((b"aba", b"x"))
                else:
                    block = bytes([97+r.randrange(24)]) * r.randrange(10, 20000)
                    line = block + pad + r.choice((b"Filter payload", b"Filter payloa!"))
                f.write(line + b"\n")
            f.write(b"Heading: Service: apidone abababaaba Filter payload")
    for family in ("selected", "fields", "latency", "levels"):
        array = family == "selected"
        with (dst / (family + (".json" if array else ".ndjson"))).open("xb") as f:
            if array:
                f.write(b"[")
            for i in range(70000):
                if array and i:
                    f.write(b",")
                key = r.randrange(1000)
                word = r.choice(("warn", "info", "fatal"))
                title = f"job-{i}-{word}"
                extra = "x" * r.randrange(12, 176)
                if family == "selected":
                    data = f'{{"title":"{title}","detail":"{extra}","score":{key}}}'
                elif family == "fields":
                    data = f'{{"title":"{title}","seq":{i},"depth":{key%64},"tag":"{extra}"}}'
                elif family == "latency":
                    gap = " " if i % 19 == 0 else ""
                    data = f'{{"id":{i},{gap}"delay":{key%500},"host":"{extra}"}}'
                else:
                    data = f'{{"seq":{i},"level":"{word}","body":"{extra}","ok":true}}'
                f.write((data+"\n").encode())
            if array:
                f.write(b"]\n")
