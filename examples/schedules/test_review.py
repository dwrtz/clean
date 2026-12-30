"""A favorable timing rule cannot override host load or a missing preflight."""
from pathlib import Path
import tempfile

from report import check, gate, tune

with tempfile.TemporaryDirectory() as t:
    job = Path(t)
    run = {"result":{"decision":"PROMOTE","reason":"all thresholds passed"}}
    tune.save(job/"run.json",run)
    for x,y,vote in [(85,85,"PROMOTE"),(99,84.99,"KEEP"),(0,99,"KEEP")]:
        (job/"load.txt").write_text(f"CPU usage: 30% idle\nCPU usage: {x}% idle\nCPU usage: {y}% idle\n")
        check(gate(run,job)["decision"]==vote,"wrong deployment decision")
    (job/"load.txt").write_text("CPU usage: 99% idle\n")
    try:
        gate(run,job)
    except ValueError as e:
        check("invalid CPU samples" in str(e),str(e))
    else:
        raise AssertionError("accepted incomplete CPU observations")
print("Preflight threshold and missing samples checked")
