# Additional generated transfer

The first two ports each use a range test. Add one new experiment after
those two, drawing a time-series query without any range test, once.
Keep the same frozen optimizer and acceptance thresholds regardless
of the generated program or its performance.

[draw.py](draw.py) belongs to the evaluation side. It samples three
different positive offsets and produces scalar C and a separately
specified Lean goal for the sum and peak of absolute changes at each
lag, over their common valid span. The scalar has one pass per lag.
The test-only control is an independently written single pass over
signed differences. A reverse loop using abs supplies the oracle.
The data families cover independent noise, extreme transitions,
plateaus and periodic signals. This is a synthetic transfer test.

Commit the generator first. Draw once with
`python3 -B examples/transfer/draw.py`, commit the resulting project
before running search and leave its sampled offsets unseen until
the vote. The seed records the draw for reproduction. Check the
six generated files and seed with `python3 -B examples/transfer/draw.py --check`.
Run as for the other projects in [PLAN.md](PLAN.md).
