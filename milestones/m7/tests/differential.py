"""Differential tests for valid isolated calls on trusted M7 heap projects.

The caller supplies cases satisfying each precondition. This tests observable
behavior on those cases. It does not prove a precondition or compiler correctness.
"""
from collections import Counter
import ctypes as ct
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

FUEL = 10000
TRACKING = Path(__file__).resolve().parents[1]/"runtime"/"tracking.c"
GUARD = (0x4C780B5EE490E07F, 0x87D0802AE61F971D)


def _require(ok, msg):
    if not ok:
        raise ValueError(msg)


def _encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def _sha(data):
    return sha256(data).hexdigest()


def _layout(unit, fn):
    # Flatten independently of ir.slots. C only exposes buffers and record fields.
    for p in fn["params"]:
        if p["type"] == "record":
            for field in unit["record"]["fields"]:
                yield p["name"] + "." + field["name"], field["type"]
        else:
            yield p["name"], p["type"]


def _visible(unit, fn):
    return [k for k, ty in _layout(unit, fn) if ty != "u64" or "." in k]


def _worker(library):
    """One isolated process per linked object. Never reuse storage across calls."""
    lib = ct.CDLL(str(Path(library).resolve()))
    unit, cases = json.loads(Path("cases.json").read_bytes())
    _require(ct.sizeof(ct.c_size_t) == ct.sizeof(ct.c_void_p) == 8, "expected LP64")
    word = ct.c_size_t
    pointer = ct.POINTER(word)
    types = {"u64": word, "bool": ct.c_bool, "ro": pointer, "rw": pointer, "owner": pointer}
    border = word * len(GUARD)
    fields = unit["record"]["fields"]

    class Record(ct.Structure):
        _fields_ = [("f_" + f["name"], types[f["type"]]) for f in fields]

    class Guarded(ct.Structure):
        _fields_ = [("lo", border), ("obj", Record), ("hi", border)]

    types["record"] = ct.POINTER(Record)
    for symbol, args, result in [
        ("cl_alloc", [word], pointer), ("cl_free", [pointer], None),
        ("cl_reset", [], None), ("cl_fail_next", [], None),
        ("cl_generation", [pointer], word), ("cl_words", [pointer], word),
        ("cl_allocations", [], word), ("cl_releases", [], word), ("cl_live", [], word),
    ]:
        func = getattr(lib, symbol)
        func.argtypes, func.restype = args, result
    functions = {f["name"]: f for f in unit["functions"]}
    calls = {}
    for name, fn in functions.items():
        calls[name] = lib[name]
        calls[name].argtypes = [types[p["type"]] for p in fn["params"]]
        calls[name].restype = types[fn["ret"]]

    # The tracker keeps its serial monotone across resets. Normalize generations
    # to the start of each isolated case so they match the model at epoch zero.
    serial = 0

    def invoke(name, data, permit):
        nonlocal serial
        lib.cl_reset()
        fn = functions[name]
        arrays, records, args = {}, {}, []
        for key, kind in _layout(unit, fn):
            if kind == "owner":
                owner = key
                words = data[key]
                initial = lib.cl_alloc(len(words)) if words else pointer()
                if words:
                    _require(lib.cl_generation(initial) == serial+1 and
                             lib.cl_words(initial) == len(words), "initial owner not registered")
                    for i, x in enumerate(words):
                        initial[i] = x
            elif kind != "u64":
                values = data[key]
                arrays[key] = (word * (len(values) + 2*len(GUARD)))(*GUARD, *values, *GUARD)

        def value(key):
            if key == owner:
                return initial
            if key in arrays:
                return ct.cast(ct.byref(arrays[key], ct.sizeof(border)), pointer)
            return data[key]

        for p in fn["params"]:
            key = p["name"]
            if p["type"] == "record":
                fields_in = [value(key + "." + f["name"]) for f in fields]
                records[key] = Guarded(border(*GUARD), Record(*fields_in), border(*GUARD))
                args.append(ct.byref(records[key].obj))
            else:
                args.append(value(key))
        if not permit:
            lib.cl_fail_next()
        result = calls[name](*args)
        issued, released, live = lib.cl_allocations(), lib.cl_releases(), lib.cl_live()
        state = {}
        for key, wrapped in records.items():
            _require(tuple(wrapped.lo) == tuple(wrapped.hi) == GUARD, f"{key} guard overwritten")
            for f in fields:
                slot = key + "." + f["name"]
                actual = getattr(wrapped.obj, "f_" + f["name"])
                if f["type"] == "u64":
                    state[slot] = actual
                else:
                    generation = 0
                    state[slot] = []
                    if actual:
                        generation = lib.cl_generation(actual) - serial
                        length = lib.cl_words(actual)
                        _require(0 < generation <= issued and length > 0, "unknown or dangling owner")
                        state[slot] = actual[:length]
                    _require(live == int(bool(actual)) == issued-released, "orphaned allocation")
                    lib.cl_free(actual)
                    _require(lib.cl_live() == 0 and lib.cl_releases() == issued, "cleanup imbalance")
        serial += issued
        g = len(GUARD)
        for key, array in arrays.items():
            _require(tuple(array[:g]) == tuple(array[-g:]) == GUARD, f"{key} guard overwritten")
            state[key] = array[g:-g]
        return [result, *(state[k] for k in _visible(unit, fn)), issued, released, generation, live]

    for name, data, permit in cases:
        print(json.dumps(invoke(name, data, permit)))


def _lean_driver(unit):
    code = ["""
namespace Differential

def number (s : String) : Nat := s.toNat?.get!

def buffer (s : String) : CL.Buf :=
  let a := (if s == "-" then [] else (s.splitOn ",").map number).toArray
  ⟨a.size, fun i => a[i]?.getD 0⟩

def dump (b : CL.Buf) : String := toString ((List.range b.size).map b.data)

def heap (s : String) : CL.Heap :=
  let b := buffer s
  ⟨if b.size == 0 then 0 else 1, 0, b, none, false⟩

def execute (xs : Array String) : String :=
  let permit := xs[1]! == "1"
  match xs[0]! with"""]
    for fn in unit["functions"]:
        name = fn["name"]
        ns = "Project.F_" + name
        inputs, outputs = [], ["toString r"]
        for i, (key, ty) in enumerate(_layout(unit, fn), 2):
            path = "t.a.p_" + key.replace(".", ".f_")
            read = {"u64":"number", "owner":"heap"}.get(ty, "buffer")
            inputs.append(f"{read} xs[{i}]!")
            if ty == "owner":
                owner_path = path
                outputs.append("dump h.buf")
            else:
                outputs.append(("toString " if ty == "u64" else "dump ") + path)
        outputs.extend("toString t.v_" + k for k in fn["locals"])
        outputs.extend(["toString h.issued", "toString h.released", "toString h.generation",
                        "if h.buf.size == 0 then \"0\" else \"1\""])
        args, pos = [], 0
        for p in fn["params"]:
            if p["type"] == "record":
                n = len(unit["record"]["fields"])
                args.append("⟨" + ", ".join(inputs[pos:pos+n]) + "⟩")
                pos += n
            else:
                args.append(inputs[pos])
                pos += 1
        code.append(f'''  | "{name}" =>
    let a : {ns}.Args := ⟨{", ".join(args)}⟩
    match {ns}.body {FUEL} ({ns}.init a permit) with
    | some (t, some r) =>
      let h := {owner_path}
      if h.dead || h.tmp.isSome then "null"
      else "[" ++ String.intercalate "," [{", ".join(outputs)}] ++ "]"
    | _ => "null"''')
    code.append('''  | _ => "null"
end Differential

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    IO.println (Differential.execute (line.trim.splitOn " ").toArray)
''')
    return "\n".join(code)


def _process(tmp, cmd, data=b""):
    env = {k:v for k,v in os.environ.items() if k not in {
        "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "CCC_OVERRIDE_OPTIONS",
        "GCC_EXEC_PREFIX", "COMPILER_PATH", "LEAN_PATH", "LEAN_SRC_PATH"}}
    p = subprocess.run(cmd, cwd=tmp, env=env, input=data, capture_output=True, timeout=120)
    _require(p.returncode == 0, f"{cmd[0]} failed ({p.returncode}) " +
             (p.stderr+p.stdout).decode(errors="replace")[:2000])
    return p.stdout.splitlines()


def _check_rows(label, lines, cases, expected):
    _require(len(lines) == len(cases), f"{label} returned {len(lines)} rows for {len(cases)} cases")
    digest = sha256(b"[")
    for i, ((name, _, _), line, want) in enumerate(zip(cases, lines, expected)):
        got = _encode(json.loads(line))
        if got != _encode(want):
            raise ValueError(f"{label} case {i} {name}: expected {str(want)[:500]}, got {got[:500]}")
        if i:
            digest.update(b",")
        digest.update(got)
    digest.update(b"]")
    return digest.hexdigest()


def compare(project: Path, cases: list, obj: Path) -> dict:
    """Batch all calls through Python IR, generated Lean and two native builds."""
    from core import emit, frontend, ir

    _require(cases, "empty test set")
    source = (project/"unit.c").read_bytes()
    spec = (project/"Spec.lean").read_text()
    supplied = obj.read_bytes()
    unit = frontend.extract(source)
    _require(unit["schema"] == 2, "expected a heap project")
    tracking = TRACKING.read_bytes()
    functions = {fn["name"]: fn for fn in unit["functions"]}
    lean = emit.generate(unit, spec, "", audit=False) + _lean_driver(unit)
    full, visible, requests = [], [], []
    for name, data, permit in cases:
        state, result = ir.run(unit, name, data, FUEL, permit=permit, epoch=0)
        fn = functions[name]
        ids = state["$live"]
        counts = [state["$issued"], state["$released"], ids[0] if ids else 0, len(ids)]
        full.append([result, *(v for k,v in state.items() if not k.startswith("$")), *counts])
        visible.append([result, *(state[k] for k in _visible(unit, fn)), *counts])
        args = [name, str(int(permit))]
        for key, ty in _layout(unit, fn):
            v = data[key]
            args.append(str(v) if ty == "u64" else (",".join(map(str, v)) or "-"))
        requests.append(" ".join(args) + "\n")

    results = {"ir": _sha(_encode(full)), "ir_visible": _sha(_encode(visible))}
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        (tmp/"tracking.c").write_bytes(tracking)
        (tmp/"unit.c").write_bytes(source)
        (tmp/"cases.json").write_bytes(_encode([unit, cases]))
        (tmp/"Differential.lean").write_text(lean)
        cmd = [frontend.CLANG, *frontend.FLAGS]
        _process(tmp, [*cmd, "-c", "unit.c", "-o", "unit.o"])
        _require((tmp/"unit.o").read_bytes() == supplied, "wrong optimized object")
        (tmp/"O3.o").write_bytes(supplied)
        _process(tmp, [*cmd, "-O0", "-c", "unit.c", "-o", "O0.o"])
        for tag in ("O0", "O3"):
            results[tag + "_object"] = _sha((tmp/(tag+".o")).read_bytes())
            _process(tmp, ["gcc", "-std=c17", "-O2", "-fPIC", "-fno-lto", "-shared",
                           "-Wl,-z,defs", "tracking.c", tag+".o", "-o", tag+".so"])
            output = _process(tmp, [sys.executable, "-I", "-B", str(Path(__file__).resolve()), tag+".so"])
            results[tag] = _check_rows(tag, output, cases, visible)
        output = _process(tmp, [os.getenv("LEAN", "lean"), "-t0", "-DwarningAsError=true",
                                "-Dlinter.unusedSimpArgs=false", "--run", "Differential.lean"],
                          "".join(requests).encode())
        results["lean"] = _check_rows("lean", output, cases, full)
    return dict(status="pass", cases=len(cases), by_function=dict(Counter(n for n,_,_ in cases)),
                permit_false=sum(not p for _,_,p in cases),
                issued=sum(r[-4] for r in visible), released=sum(r[-3] for r in visible),
                cleaned_up=sum(r[-1] for r in visible),
                fuel=FUEL, sha256=dict(results, cases=_sha(_encode(cases)), lean_driver=_sha(lean.encode()),
                                       source=_sha(source), tracking=_sha(tracking),
                                       harness=_sha(Path(__file__).read_bytes())))


if __name__ == "__main__":
    _worker(sys.argv[1])
