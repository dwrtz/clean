"""Simple independent line, decimal, row and rejection oracles."""
import json
import random
import subprocess
import sys
import tempfile
from pathlib import Path


def compare(tool, args, path, data, expect, status=0):
    path.write_bytes(data)
    result = subprocess.run([tool, "--strict-fast", *args, path], capture_output=True, timeout=12)
    if (result.returncode, result.stdout) != (status, expect):
        raise ValueError((tool, args, len(data), result.returncode, result.stderr[:500],
                          result.stdout[:100], status, expect[:100]))


def lines(exe, path, rng):
    n = 0
    for w in [6, 7, 8, 9, 12, 14, 15, 16, 17, 32, 67]:
        left = ("ab"*(w+1))[:w].encode()
        for right in [b"", b"a", b"aba", left, b"z"*80]:
            samples = []
            for offset in [0, 1, 15, 16, 31, 32, 62, 63, 64, 65, 126, 127, 128, 129, 4096]:
                samples += [b"x"*offset + left + right,
                            b"x"*offset + left + right[:2] + b"\n" + right,
                            b"x"*offset + left + b"ab" + left + right + left + right]
            for _ in range(60):
                data = rng.randbytes(rng.randrange(90)).replace(b"\0", b".")
                samples.append(data + rng.choice([left, left[:-1]]) + data + rng.choice([right, b""]))
            pattern = (left + (b".*" + right if right else b"")).decode()
            for data in (left[:-1], b"\n".join(samples) + b"\n" + left + right):
                expected = 0
                for line in data.split(b"\n"):
                    i = line.find(left)
                    expected += i >= 0 and right in line[i+len(left):]
                compare(exe, ["-j1", "-c", pattern], path, data,
                        f"{expected}\n".encode() if expected else b"", int(not expected))
                n += 1
    data = b"abcdef" + b"x"*(1<<20) + b"xyz\nabcdefxyz\nabcdef\nxyz"
    compare(exe, ["-j1", "-c", "abcdef.*xyz"], path, data, b"2\n")
    compare(exe, ["-j1", "-c", "abcdef"], path, b"", b"", 1)
    return n+2


def rows(exe, path, rng):
    n = 0
    for array in [True, False]:
        for limit in [0, 1, 9, 10, 99, 100, 999999999999999]:
            scores = [limit, max(0, limit-1), min(limit+1, 10**15-1)]
            records = [{"name": f"id {i}", "score": rng.choice(scores+[rng.randrange(10**15)]),
                        "skipped": "z" * rng.randrange(220), "ok": i % 3 == 0} for i in range(160)]
            for fancy in [False, True]:
                if fancy:
                    records[75]["skipped"] = "trick },{"
                data = [json.dumps(r, separators=(", " if fancy and i % 5 else ",", ":"))
                        for i,r in enumerate(records)]
                inp = ("[" + ",".join(data) + "]" if array else "\n".join(data)).encode()
                want = "".join(r["name"] + "\n" for r in records if r["score"] >= limit)
                query = (".[] | " if array else "") + f"select(.score >= {limit}) | .name"
                compare(exe, ["-r", query], path, inp, want.encode())
                n += 1
    # A malformed unselected field must invalidate even previously emitted batches.
    record = b'{"score":2,"name":"a","ignored":"abcdefghijklmnopqrstuv"}\n'
    for ix in range(16):
        for invalid in [b"\x00", b"\x1f", b"\x7f", b"\x80", b"\\", b'"']:
            bad = record.replace(b":2", b":0").replace(b"abcdefghijklmnopqrstuv",
                                                      b"a"*ix + invalid + b"a"*20)
            compare(exe, ["-r", "select(.score >= 1) | .name"], path,
                    record * (17 + ix) + bad + record * 10, b"", 2)
            n += 1
    return n


def test(folder, suffix=""):
    rng = random.Random(80491)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "input"
        return dict(grep=lines(folder / ("cgrep"+suffix), path, rng),
                    jq=rows(folder / ("cjq"+suffix), path, rng))


if __name__ == "__main__":
    print(test(Path(sys.argv[1]), *sys.argv[2:]))
