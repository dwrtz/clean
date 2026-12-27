#!/usr/bin/env python3
"""Measure cl48 through the public ABI. Run after make build/libcl48.so.

No filter design code is used. The entire realized polyphase bank is recovered
from impulses, then checked against the shipped coefficients. Tone measurements
include input quantization, accumulation and output rounding in the C paths.
"""
import argparse
import ctypes as ct
import hashlib
import json
from pathlib import Path
import re

import numpy as np
from scipy.fft import rfft

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "results" / "quality.json"
FS, OUT, UP, DOWN = 48_000, 44_100, 147, 160
NYQUIST = OUT // 2
# name, passband edge, minimum stopband rejection, maximum 1 kHz delay (µs)
PROFILES = [("fast", 18_000, 90, 70), ("hifi", 20_000, 110, 80),
            ("linear", 20_000, 110, 1501)]
PROBES = (20, 990, 1000, 1010, 10000, 18000, 19000, 20000, 21000, 22000,
          22050, 22051, 22100, 22500, 23000, 23500, 23999)


def require(test, message):
    if not test:
        raise AssertionError(message)


class Counters(ct.Structure):
    _fields_ = [(name, ct.c_uint64) for name in ("dispatched", "completed", "recomputed",
                                                 "busy", "offered_samples", "used_samples")]


def load_library():
    # A by-value ABI mismatch would overwrite the ctypes return buffer.
    header = (ROOT / "include" / "cl48.h").read_text()
    declaration = header.split("} cl48_stats;")[0].rsplit("typedef struct {", 1)[1]
    fields = [x.strip() for line in re.findall(r"uint64_t ([^;]+);", declaration)
              for x in line.split(",")]
    require(fields == [x for x, _ in Counters._fields_], "stats ABI mismatch")
    dll = ct.CDLL(str(ROOT / "build" / "libcl48.so"))
    ptr, uint, size = ct.c_void_p, ct.c_uint, ct.c_size_t
    for name, result, params in (
        ("create", ptr, [uint, uint, ct.c_int, uint]),
        ("destroy", None, [ptr]), ("reset", None, [ptr]),
        ("taps", uint, [ptr]), ("backend", ct.c_char_p, [ptr]),
        ("counters", Counters, [ptr]),
        ("predict", size, [ptr, size]),
        ("interleaved", size, [ptr, ct.POINTER(ct.c_float), size]),
    ):
        func = getattr(dll, "cl48_" + name)
        func.restype, func.argtypes = result, params
    return dll


def run(dll, q, flags, x, *, threads=1, partition=None):
    """Run a fresh stream. Optionally repeat after reset in irregular chunks."""
    channels = x.shape[1]
    state = dll.cl48_create(channels, threads, q, flags)
    require(state, f"create({channels}, {threads}, {q}, {flags}) failed")

    def stream(sizes):
        blocks = []
        read = written = 0
        for n in sizes:
            n = min(n, len(x) - read)
            block = x[read:read+n]
            storage = np.full(block.size + 64, -1234.5, dtype=np.float32)
            io = storage[32:-32].reshape(n, channels)
            io[:] = block
            read += n
            expected = (read * UP + DOWN - 1) // DOWN - written
            require(dll.cl48_predict(state, n) == expected, "prediction drift")
            buf = io.ctypes.data_as(ct.POINTER(ct.c_float)) if n else None
            got = dll.cl48_interleaved(state, buf, n)
            require(got == expected, f"{read} input frames: {got} vs {expected}")
            require(np.all(storage[:32] == -1234.5) and np.all(storage[-32:] == -1234.5)
                    and np.array_equal(io[got:], block[got:]), "write outside output prefix")
            blocks.append(io[:got].copy())
            written += got
        require(read == len(x), "incomplete test partition")
        out = np.concatenate(blocks)
        require(np.isfinite(out).all(), "nonfinite output")
        return out

    try:
        y = stream([len(x)])
        if threads > 1:
            stats = dll.cl48_counters(state)
            require(stats.dispatched > 0 and
                    stats.dispatched == stats.completed + stats.recomputed,
                    "no worker dispatch or lost results")
        if partition is not None:
            dll.cl48_reset(state)
            other = stream(partition)
            require(y.tobytes() == other.tobytes(), "reset or partition changes samples")
        return y, dll.cl48_taps(state), dll.cl48_backend(state).decode()
    finally:
        dll.cl48_destroy(state)


def coefficients(name):
    source = (ROOT / "src" / "coeffs.h").read_text()
    rows = source.split("src_" + name + "[", 1)[1].split(";", 1)[0]
    values = re.findall(r"(-?0x[0-9a-f.]+p[+-]?\d+)f", rows)
    return np.array([float.fromhex(v) for v in values], np.float32).reshape(UP, -1)[:, ::-1]


def delay(frames):
    return {"input_frames": float(frames), "us": float(frames * 1e6 / FS)}


def impulses(dll, q, flags, table):
    # 321 > maximum filter length and 321 mod 160 = 1. This exercises each
    # input alignment once, with no overlapping impulse responses.
    spacing = 2 * DOWN + 1
    x = np.zeros((spacing * DOWN, 1), np.float32)
    x[::spacing] = 1
    y, taps, backend = run(dll, q, flags, x)
    y = y[:, 0]
    require(taps == table.shape[1] < spacing, "unexpected tap count")
    i, phase = divmod(np.arange(len(y)) * DOWN, UP)
    pulse, lag = divmod(i, spacing)
    active = lag < taps
    bins = (phase * taps + lag)[active]
    require(np.all(np.bincount(bins, minlength=table.size) == 1), "impulse coverage")
    require(not np.any(y[~active]), "response persists beyond FIR support")
    h = np.empty_like(table)
    h[phase[active], lag[active]] = y[active]
    np.testing.assert_array_equal(h, table, err_msg=f"{backend} impulse response")

    peaks = np.array([np.argmax(np.abs(y) * (pulse == j)) for j in range(DOWN)])
    age = lag[peaks] + phase[peaks] / UP
    metrics = {
        "phase_tap_pairs": h.size,
        "sha256_phase_then_lag_f32le": hashlib.sha256(h.astype("<f4").tobytes()).hexdigest(),
        "peak_first_impulse_output_frame": int(peaks[0]),
        "peak_min": delay(age.min()), "peak_median": delay(np.median(age)),
        "peak_max": delay(age.max()),
    }
    return h.astype(float), metrics, backend


def db(value):
    return 20 * np.log10(np.maximum(value, 1e-20))


def spectrum(h, edge, rejection, latency):
    """Demodulate each fractional delay, then separate carrier and images.

    Each 147-output period visits every phase. After demodulation, the phase
    mean is the wanted complex gain. Its residual variance is summed image
    power (Parseval). Above Nyquist, ALL output power counts as aliasing.
    """
    freq = np.arange(FS // 2 + 1)
    mean = np.zeros(freq.size, complex)
    m2 = np.zeros(freq.size)
    for p, row in enumerate(h):
        response = rfft(row, n=FS) * np.exp(-2j * np.pi * freq * p / (UP * FS))
        delta = response - mean
        mean += delta / (p + 1)
        m2 += abs(delta)**2 * (p / (p + 1))
    images = np.sqrt(m2 / UP)
    gain = abs(mean)
    rms = np.hypot(gain, images)
    band = slice(0, edge + 1)
    ripple = abs(db(gain[band])).max()
    image_db = db(images[band] / gain[band]).max()
    alias_db = db(rms[NYQUIST:]).max()
    require(ripple <= 0.002, f"passband error {ripple} dB")
    require(image_db <= -rejection, f"passband images {image_db} dBc")
    require(alias_db <= -rejection, f"stopband output {alias_db} dB")

    # -d arg H / d omega, including the fractional phase of each branch.
    age = np.arange(h.shape[1]) + np.arange(UP)[:, None] / UP
    delays = {}
    for f in sorted({0, 1000, 10000, 18000, edge}):
        z = h * np.exp((-2j * np.pi * f / FS) * age)
        delays[str(f)] = delay(((age * z).sum() / z.sum()).real)
    require(delays["1000"]["us"] <= latency, "1 kHz group delay exceeds budget")
    return {
        "passband_edge_hz": edge, "max_abs_passband_error_db": ripple,
        "worst_passband_images_dbc": image_db, "worst_stopband_rms_db": alias_db,
        "worst_stopband_hz": int(NYQUIST + np.argmax(rms[NYQUIST:])),
        "group_delay_by_hz": delays,
    }, mean, rms


def random_stream(dll, q, flags, h):
    # 160 single-frame calls include all timing residues and zero-output calls.
    chunks = [0] + [1] * DOWN + [7, 31, 64, 127, 146, 147, 148, 159, 160, 161,
                                255, 256, 257, 511, 512, 513, 1023, 1024, 1025, 8191, 0]
    # Eight channels exceed the dispatch threshold even in the fast profile.
    x = np.random.default_rng(20483).uniform(-1, 1, (sum(chunks), 8)).astype(np.float32)
    x[:, 1] = 0
    y, _, _ = run(dll, q, flags, x, threads=2, partition=chunks)
    require(not np.any(y[:, 1]), "crosstalk into silent channel")
    serial, _, _ = run(dll, q, flags, x)
    require(y.tobytes() == serial.tobytes(), "worker count changes output")

    # Independent direct convolution in double, indexed from the absolute
    # output number. Bound temporary memory even for longer test streams.
    taps = h.shape[1]
    padded = np.pad(x.astype(float), ((taps-1, 0), (0, 0)))
    windows = np.lib.stride_tricks.sliding_window_view(padded, taps, axis=0)
    reference = np.empty(y.shape)
    for a in range(0, len(y), 1024):
        i, p = divmod(np.arange(a, min(a+1024, len(y))) * DOWN, UP)
        reference[a:a+1024] = np.einsum("jck,jk->jc", windows[i], h[p, ::-1])
    error = abs(y - reference).max()
    require(error < 2e-6, f"reference mismatch {error}")
    dc, _, _ = run(dll, q, flags, np.ones((4 * DOWN, 1), np.float32))
    dc_error = float(abs(dc[2*UP:] - 1).max())
    require(dc_error < 2e-6, f"DC error {dc_error}")
    return {"max_error_vs_f64": error, "max_dc_error": dc_error, "channels": x.shape[1],
            "partition_calls": len(chunks), "partition_input_frames": len(x),
            "partition_output_frames": len(y), "partition_bit_exact": True,
            "worker_bit_exact": True, "silent_channel_peak": 0.0}


def tones(dll, q, flags, mean, rms, edge, rejection, group):
    # cos + i sin exercises both input phases even at 22.05 kHz, where a
    # single real probe can cancel. Skip the transient and keep full cycles
    # of the rational phase schedule. No FFT window or bin rounding.
    t_in = np.arange(34 * DOWN) / FS
    t_out = np.arange(34 * UP) / OUT
    measured = {}
    responses = {}
    for f in PROBES:
        theta = 2 * np.pi * f * t_in
        x = np.column_stack((np.cos(theta), np.sin(theta))).astype(np.float32)
        y, _, _ = run(dll, q, flags, x)
        v = (y[:, 0].astype(float) + 1j*y[:, 1].astype(float)) * np.exp(-2j*np.pi*f*t_out)
        steady = v[2*UP:].reshape(-1, UP)
        level = np.sqrt(np.mean(abs(steady)**2))
        carrier = steady.mean()
        require(abs(carrier - mean[f]) < 2e-6 and abs(level - rms[f]) < 2e-6,
                f"tone mismatch at {f} Hz")
        if f <= edge:
            require(abs(db(abs(carrier))) < 0.002, f"gain error at {f} Hz")
        if f >= NYQUIST:
            require(db(level) < -rejection, f"alias at {f} Hz")
        measured[str(f)] = float(db(level))
        if f in (990, 1010):
            responses[f] = steady.mean(axis=0)

    # Centered phase slope across the 1 kHz carrier for each output phase.
    lo, hi = responses[990], responses[1010]
    slope = -FS / (2 * np.pi * 20)
    avg = np.angle(hi.mean() / lo.mean()) * slope
    by_phase = np.angle(hi / lo) * slope
    require(abs(by_phase - group).max() < 0.005, "1 kHz group delay mismatch")
    return {"tone_rms_db_by_hz": measured, "group_1khz": delay(avg),
            "group_1khz_phase_min": delay(by_phase.min()),
            "group_1khz_phase_max": delay(by_phase.max())}


def measure(dll, q):
    name, edge, rejection, latency = PROFILES[q]
    table = coefficients(name)
    result = {"taps": table.shape[1]}
    for mode, flags in (("scalar", 1), ("automatic", 0)):
        h, metrics, backend = impulses(dll, q, flags, table)
        if flags:
            spec, mean, rms = spectrum(h, edge, rejection, latency)
            result.update(impulse=metrics, spectrum=spec)
        stats = random_stream(dll, q, flags, h)
        stats.update(tones(dll, q, flags, mean, rms, edge, rejection,
                           spec["group_delay_by_hz"]["1000"]["input_frames"]))
        result[mode] = {"backend": backend, **stats}
        print(f"{name} {mode} ({backend}): 1 kHz {stats['group_1khz']['us']:.2f} µs,"
              f" peak error {stats['max_error_vs_f64']:.2g},"
              f" worst stopband {spec['worst_stopband_rms_db']:.2f} dB")
    return result


def check_archive(actual, saved, path=""):
    """Allow CPU-dependent accumulation noise, including near spectral zeros."""
    if isinstance(actual, dict):
        require(actual.keys() == saved.keys(), f"{path} fields changed")
        for name, value in actual.items():
            check_archive(value, saved[name], f"{path}/{name}")
    elif path.endswith("/automatic/backend"):
        return  # Portable reference across scalar, AVX2 and AVX-512 machines.
    elif "/tone_rms_db_by_hz/" in path:
        # Compare linear amplitudes near the roundoff floor.
        require(abs(10**(actual/20) - 10**(saved/20)) < 2e-6, path)
    elif isinstance(actual, float):
        tol = 2e-6
        if "/group_1khz" in path:
            tol = 0.1 if path.endswith("/us") else 0.005
        require(abs(saved-actual) < tol, f"{path}: {actual} vs saved {saved}")
    else:
        require(saved == actual, f"{path}: {actual} vs saved {saved}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="refresh the measured report")
    mode.add_argument("--check", action="store_true", help="compare to saved report (default)")
    args = cli.parse_args()
    dll = load_library()
    report = {"input_hz": FS, "output_hz": OUT, "spectrum_step_hz": 1,
              "stopband_start_hz": NYQUIST, "impulse_alignments": DOWN}
    for q, (name, *_) in enumerate(PROFILES):
        report[name] = measure(dll, q)
    if args.write:
        REPORT.parent.mkdir(exist_ok=True)
        REPORT.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
    else:
        check_archive(report, json.loads(REPORT.read_text()))


if __name__ == "__main__":
    main()
