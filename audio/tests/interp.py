#!/usr/bin/env python3
"""Audit the static fractional FIRs in isolation with Q32 kernel coordinates.

For each ppm command, model 44.1 kHz playout as the reference clock. Input
samples arrive at 44100*step/(147*2**32) Hz, including rounding of the step.
Supply real past samples so the test has no filter startup transient.
"""
import argparse
import ctypes as ct
import json
from pathlib import Path

import numpy as np

from quality import coefficients, require

BASE = Path(__file__).resolve().parents[1]
OUTPUT = BASE / "results" / "interp.json"
TICK, UNIT = 1 << 32, 147 << 32
PPM = [-2000, -500, -125, 0, 125, 500, 2000]
FREQUENCIES = [20, 1000, 10000, 17900, 18000, 19900, 20000, 22050,
               22060, 22080, 22100, 22200, 22500, 23000, 23500, 23900]
PROFILES = ["fast", "hifi", "linear"]
PTR = ct.POINTER(ct.c_float)


def load(path):
    api = ct.CDLL(str(path.resolve()))
    api.interp.restype = ct.c_char_p
    api.interp.argtypes = [ct.c_uint, ct.c_uint, PTR, ct.c_uint, PTR,
                           ct.c_uint64, ct.c_uint64, ct.c_uint]
    api.exact_ticks.argtypes = [ct.c_uint, ct.c_uint]
    api.exact_ticks.restype = ct.c_int
    return api


def step_at(ppm):
    return ((160 << 32) * (1000000 + ppm) + 500000) // 1000000


def evaluate(api, q, flags, src, cursor, step, n, stride=1):
    source = np.require(src, dtype=np.float32, requirements=["C"])
    dest = np.full((n+2, stride), -123, dtype=np.float32)
    out = dest[1:-1]
    name = api.interp(q, flags, out.ctypes.data_as(PTR), stride,
                      source.ctypes.data_as(PTR), cursor, step, n)
    require(name and np.all(np.isfinite(out)), "missing kernel or nonfinite value")
    require(np.all(dest[[0,-1]] == -123) and np.all(out[:, 1:] == -123),
            "strided write crossed output boundary")
    return out[:, 0], name.decode()


def reference(table, source, r, step, n):
    # Independently evaluate the Lagrange basis on rows with lags newest first.
    x = r + step*np.arange(n, dtype=np.int64)
    idx, tick = divmod(x, UNIT)
    p = tick / TICK
    first = np.clip(tick // TICK - 1, 0, 143)
    u = p - first
    y = np.zeros(n)
    windows = np.lib.stride_tricks.sliding_window_view(source, table.shape[1])
    for j in range(4):
        w = np.ones(n)
        for k in range(4):
            if k != j:
                w *= (u-k)/(j-k)
        # Limit temporaries to chunks for a long drift run.
        for b in range(0, n, 1024):
            sl = slice(b, b+1024)
            value = np.einsum("ij,ij->i", windows[idx[sl], ::-1], table[first[sl]+j])
            y[sl] += value*w[sl]
    return y


def validate(api, q, flags, h):
    status = api.exact_ticks(q, flags)
    if status == 0:
        return None
    require(status == 1, "integer path changed samples")
    peak = 0.0
    rms = 0.0
    trials = [(UNIT-1, step_at(337), 8192), (11*UNIT+1, step_at(-911), 8192)]
    # Exercise every row with a subphase directly beside each boundary.
    trials += [(fraction, step_at(0), 147) for fraction in [1, TICK//2, TICK-1]]
    rng = np.random.default_rng(521)
    for r, step, n in trials:
        last = (r + step*(n-1))//UNIT
        x = rng.uniform(-1, 1, last+h.shape[1]).astype(np.float32)
        y, name = evaluate(api, q, flags, x, r, step, n, stride=7)
        ref = reference(h, x.astype(float), r, step, n)
        peak = max(peak, float(abs(y-ref).max()))
        rms = max(rms, float(np.mean((y-ref)**2)**.5))
        for i in range(0, n, 137):
            pos, carry = divmod(r + i*step, UNIT)
            z, _ = evaluate(api, q, flags, x[pos:], carry, step, min(n-i,137))
            require(z.tobytes() == y[i:i+137].tobytes(), "slice rebase mismatch")
    require(peak < 1.5e-5 and rms < 5e-7, f"{name} f64 error {peak}, {rms}")
    return name, dict(integer_bit_exact=True, slice_bit_exact=True, max_abs_error=peak,
                      worst_rms_error=rms)


def probe(api, q, taps, ppm):
    # Integer-Hz tones in a one-second observation at 44.1 kHz are coherent.
    n = 44100
    step = step_at(ppm)
    fs_in = 44100*step/UNIT
    count = (n-1)*step//UNIT+1
    t = np.arange(1-taps, count) * (2j*np.pi/fs_in)
    out_t = np.arange(n) * (-2j*np.pi/44100)
    edge = 18000 if q == 0 else 20000
    rms_db = {}
    worst_image = -999.0
    for hz in FREQUENCIES:
        tone = np.exp(hz*t)
        a, name = evaluate(api, q, 0, tone.real, 0, step, n)
        b, _ = evaluate(api, q, 0, tone.imag, 0, step, n)
        y = a.astype(np.float64)+1j*b.astype(np.float64)
        level = np.sqrt(np.mean(abs(y)**2))
        rms_db[str(hz)] = float(20*np.log10(level))
        if hz <= edge:
            demod = y*np.exp(hz*out_t)
            carrier = demod.mean()
            ratio = np.sqrt(np.mean(abs(demod-carrier)**2))/abs(carrier)
            worst_image = max(worst_image, float(20*np.log10(ratio)))
    pass_error = max(abs(rms_db[str(hz)]) for hz in FREQUENCIES if hz <= edge)
    alias = max(rms_db[str(hz)] for hz in FREQUENCIES if hz >= 22050)
    require(pass_error < .01, f"{name} drift {ppm} passband {pass_error}")
    require(worst_image < (-85 if q == 0 else -105), f"{name} drift {ppm} images {worst_image}")
    require(alias < (-80 if q == 0 else -95), f"{name} drift {ppm} alias {alias}")
    return dict(ppm=ppm, step=step, input_hz=fs_in, kernel=name, worst_pass_error_db=pass_error,
                worst_pass_residual_dbc=worst_image, worst_alias_rms_db=alias,
                tone_rms_db=rms_db)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, default=BASE / "build" / "interp.so")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    api = load(args.library)
    report = {"output_hz": 44100, "output_frames_per_probe": 44100,
              "frequencies_hz": FREQUENCIES, "commands_ppm": PPM}
    for q, label in enumerate(PROFILES):
        h = coefficients(label).astype(float)
        backends = {}
        for flags in (1, 2, 4):
            result = validate(api, q, flags, h)
            if result:
                backends[result[0]] = result[1]
        require("scalar" in backends, "missing scalar path")
        tones = [probe(api, q, h.shape[1], ppm) for ppm in PPM]
        report[label] = {"tested_kernels": backends, "probes": tones}
        print(label, tones[0]["kernel"], "worst probe levels",
              f"pass {max(t['worst_pass_error_db'] for t in tones):.6f} dB,",
              f"residual {max(t['worst_pass_residual_dbc'] for t in tones):.2f} dBc,",
              f"stop {max(t['worst_alias_rms_db'] for t in tones):.2f} dB")
    if args.write:
        OUTPUT.parent.mkdir(exist_ok=True)
        OUTPUT.write_text(json.dumps(report, indent=2, allow_nan=False)+"\n")
    else:
        # Different SIMD kernels can have different output roundoff. Compare
        # physical amplitudes to avoid unstable dB comparisons near zero.
        saved = json.loads(OUTPUT.read_text())
        for label in PROFILES:
            for row, ref in zip(report[label]["probes"], saved[label]["probes"], strict=True):
                require(row["step"] == ref["step"], "step mismatch")
                for freq, db in row["tone_rms_db"].items():
                    require(abs(10**(db/20)-10**(ref["tone_rms_db"][freq]/20)) < 2e-6,
                            f"{label} {freq} Hz amplitude mismatch")


if __name__ == "__main__":
    main()
