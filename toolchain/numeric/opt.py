"""Numerical schedules use the shared test, verify, freeze, and time runner."""
import subprocess
import sys
import kernel

if __name__ == "__main__":
    try:
        if "--frozen" in sys.argv:
            kernel.frozen()
            sys.argv.remove("--frozen")
        if "--replay" not in sys.argv:
            sys.argv.extend(["--kind","numeric"])
        kernel.tune.main()
    except (ValueError,OSError,subprocess.SubprocessError) as e:
        raise SystemExit(str(e)) from e
