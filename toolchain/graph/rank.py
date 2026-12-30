"""One ordering for live verification and replay. Never read holdout data."""
import optimize


def ranking(run):
    eligible = [k for k in run["order"] if run["attempts"][k]["tested"]]
    times = optimize.score(run["screen"], eligible, run["policy"]["tasks"],
                           run["policy"]["screen"])
    return sorted((k for k in eligible if k != optimize.BASE),
                  key=lambda k: sum(times[k].values()))


def schedule(run, exhaustive=False):
    if not run["attempts"][optimize.BASE]["tested"]:
        return
    order = ranking(run)
    yield optimize.BASE
    if not run["attempts"][optimize.BASE]["verified"] and not exhaustive:
        return
    for name in order:
        yield name
        if run["attempts"][name]["verified"] and not exhaustive:
            break


def check_order(run):
    expected = list(schedule(run, run["exhaustive"]))
    optimize.check(run["proof_order"] == expected, "wrong proof order")
    for key, entry in run["attempts"].items():
        optimize.check((key in expected) == ("proof_seconds" in entry) and
                       (key in expected or not entry["verified"]), "unexpected proof status")
