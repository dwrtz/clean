"""Small-signal sample-domain check for an unsaturated, uniform arrival model."""
import argparse
import numpy as np


def system(block, tau, kp, ki):
    dt = block / 44100
    alpha = dt / (tau + dt)
    # State immediately before controller update is queue error, filtered
    # queue error and integral in ppm. Update in the order of track().
    f = np.array([alpha, 1-alpha, 0.0])
    integral = np.array([0., 0., 1.]) + ki * dt * f
    error = np.array([1., 0., 0.]) - .048 * dt * (kp*f + integral)
    return np.stack([error, f, integral])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tau", type=float, default=.2)
    parser.add_argument("--kp", type=float, default=24.)
    parser.add_argument("--ki", type=float, default=7.)
    opts = parser.parse_args()
    if min(opts.tau, opts.kp, opts.ki) < 0:
        parser.error("parameters must be nonnegative")
    print("Continuous poles", np.roots([opts.tau, 1, .048*opts.kp, .048*opts.ki]))
    for m in (8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096):
        poles = np.linalg.eigvals(system(m, opts.tau, opts.kp, opts.ki))
        radius = max(abs(poles))
        print(f"{m:4d} frames   radius {radius:.9f}   poles {poles}")
        if radius >= 1:
            raise SystemExit("Linearization is not asymptotically stable at this block length")
