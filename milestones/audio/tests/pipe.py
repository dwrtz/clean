#!/usr/bin/env python3
"""Check stream framing, bounded read latency and optional FIR draining."""

from pathlib import Path
import random
import select
import struct
import subprocess

CLI = Path(__file__).resolve().parents[1] / "build" / "cl48"
RNG = random.Random(48000)


def frames(n):
    return (147 * n + 159) // 160


def run(data, *args, ok=True):
    proc = subprocess.run([CLI, *args], input=data, capture_output=True, timeout=10)
    assert (proc.returncode == 0) == ok, (args, proc.returncode, proc.stderr)
    if not ok:
        assert proc.stderr
    return proc


def fragmented(data, stride, *args):
    """Read all currently due outputs *before* sending further input or EOF."""
    proc = subprocess.Popen([CLI, *args], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, bufsize=0)
    out = bytearray()
    try:
        # Give exactly one frame first, then split subsequent frames and floats.
        pos = 0
        chunk = stride
        while pos < len(data):
            pos += proc.stdin.write(data[pos:pos + chunk])
            due = frames(pos // stride) * stride
            while len(out) < due:
                assert select.select([proc.stdout], [], [], 4)[0], ("stalled", pos, due)
                result = proc.stdout.read(due - len(out))
                assert result, ("premature EOF", pos, due)
                out.extend(result)
            chunk = 1 if pos == stride else RNG.randint(1, 613)
        rest, err = proc.communicate(timeout=5)
        assert proc.returncode == 0 and not err, (args, err)
        assert not rest, "unexpected flush after EOF"
        return bytes(out)
    finally:
        if proc.poll() is None:
            proc.kill()
        proc.wait()


def samples(n):
    return struct.pack(f"<{n}f", *(RNG.uniform(-0.8, 0.8) for _ in range(n)))


def main():
    assert not run(b"", "--tail").stdout
    for channels, quality, taps in [(2, "hifi", 144), (1, "fast", 64), (7, "linear", 144)]:
        n = 4099
        stride = channels * 4
        args = ["-c", str(channels), "-q", quality]
        data = samples(n * channels)
        expected = run(data, *args, "-b", "4096").stdout
        assert len(expected) == frames(n) * stride and any(expected)
        if channels == 2:
            assert fragmented(data, stride) == expected
        else:
            assert fragmented(data, stride, *args, "-b", "29") == expected
        assert run(data, *args, "-b", "128", "-t", "2", "--spin").stdout == expected
        drained = run(data, *args, "-b", "1", "--tail", "--stats")
        assert len(drained.stdout) == frames(n + taps - 1) * stride
        assert drained.stdout == run(data + bytes(stride * (taps - 1)), *args).stdout
        assert drained.stdout[:len(expected)] == expected
        assert f"input_frames={n} ".encode() in drained.stderr
        assert f"padding_frames={taps - 1} ".encode() in drained.stderr
        assert f"output_frames={frames(n + taps - 1)} ".encode() in drained.stderr
        truncated = run(data + bytes(stride - 1), *args, "--tail", ok=False)
        assert truncated.stdout == expected and b"truncated" in truncated.stderr
    for args in [("-b", "0"), ("-b", "3.5"), ("-t", "-1"), ("-c", "65"),
                 ("-q", "other"), ("--unknown",), ("-b",)]:
        assert not run(b"", *args, ok=False).stdout
    print("Verified CLI framing, immediate first output, byte continuity and tail draining")


if __name__ == "__main__":
    main()
