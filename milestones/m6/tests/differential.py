"""Differential tests for valid isolated calls on trusted M6 projects.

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
    types = {"u64": word, "bool": ct.c_bool, "ro": pointer, "rw": pointer}
    border = word * len(GUARD)
    if unit["record"]:
        fields = unit["record"]["fields"]

        class Record(ct.Structure):
            _fields_ = [("f_" + f["name"], types[f["type"]]) for f in fields]

        class Guarded(ct.Structure):
            _fields_ = [("lo", border), ("obj", Record), ("hi", border)]

        types["record"] = ct.POINTER(Record)
    functions = {f["name"]: f for f in unit["functions"]}
    calls = {}
    for name, fn in functions.items():
        calls[name] = lib[name]
        calls[name].argtypes = [types[p["type"]] for p in fn["params"]]
        calls[name].restype = types[fn["ret"]]

    def invoke(name, data):
        fn = functions[name]
        arrays, records, args = {}, {}, []
        for key, kind in _layout(unit, fn):
            if kind != "u64":
                values = data[key]
                arrays[key] = (word * (len(values) + 2*len(GUARD)))(*GUARD, *values, *GUARD)

        def value(key):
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
        result = calls[name](*args)
        state = {}
        for key, wrapped in records.items():
            _require(tuple(wrapped.lo) == tuple(wrapped.hi) == GUARD, f"{key} guard overwritten")
            for f in fields:
                slot = key + "." + f["name"]
                actual = getattr(wrapped.obj, "f_" + f["name"])
                if f["type"] == "u64":
                    state[slot] = actual
                else:
                    _require(ct.cast(actual, ct.c_void_p).value == ct.cast(value(slot), ct.c_void_p).value,
                             f"{slot} pointer changed")
        g = len(GUARD)
        for key, array in arrays.items():
            _require(tuple(array[:g]) == tuple(array[-g:]) == GUARD, f"{key} guard overwritten")
            state[key] = array[g:-g]
        return [result, *(state[k] for k in _visible(unit, fn))]

    for name, data in cases:
        print(json.dumps(invoke(name, data)))


def _lean_driver(unit):
    code = ["""
namespace Differential

def number (s : String) : Nat := s.toNat?.get!

def buffer (s : String) : CL.Buf :=
  let a := (if s == "-" then [] else (s.splitOn ",").map number).toArray
  ⟨a.size, fun i => a[i]?.getD 0⟩

def dump (b : CL.Buf) : String := toString ((List.range b.size).map b.data)

def execute (xs : Array String) : String :=
  match xs[0]! with"""]
    for fn in unit["functions"]:
        name = fn["name"]
        ns = "Project.F_" + name
        inputs, outputs = [], ["toString r"]
        for i, (key, ty) in enumerate(_layout(unit, fn), 1):
            path = "t.a.p_" + key.replace(".", ".f_")
            inputs.append(("number" if ty == "u64" else "buffer") + f" xs[{i}]!")
            outputs.append(("toString " if ty == "u64" else "dump ") + path)
        outputs.extend("toString t.v_" + k for k in fn["locals"])
        args, pos = [], 0
        for p in fn["params"]:
            if p["type"] == "record":
                n = len(unit["record"]["fields"])
                args.append("⟨" + ", ".join(inputs[pos:pos+n]) + "⟩")
                pos += n
            else:
                args.append(inputs[pos])
                pos += 1
        state = "t" if len(outputs) > 1 else "_t"
        code.append(f'''  | "{name}" =>
    let a : {ns}.Args := ⟨{", ".join(args)}⟩
    match {ns}.body {FUEL} ({ns}.init a) with
    | some ({state}, some r) => "[" ++ String.intercalate "," [{", ".join(outputs)}] ++ "]"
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
    for i, ((name, _), line, want) in enumerate(zip(cases, lines, expected)):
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
    functions = {fn["name"]: fn for fn in unit["functions"]}
    lean = emit.generate(unit, spec, "", audit=False) + _lean_driver(unit)
    full, visible, requests = [], [], []
    for name, data in cases:
        state, result = ir.run(unit, name, data, FUEL)
        fn = functions[name]
        full.append([result, *state.values()])
        visible.append([result, *(state[k] for k in _visible(unit, fn))])
        args = [name]
        for key, ty in _layout(unit, fn):
            v = data[key]
            args.append(str(v) if ty == "u64" else (",".join(map(str, v)) or "-"))
        requests.append(" ".join(args) + "\n")

    results = {"ir": _sha(_encode(full)), "ir_visible": _sha(_encode(visible))}
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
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
            _process(tmp, ["gcc", "-shared", "-Wl,-z,defs", tag+".o", "-o", tag+".so"])
            output = _process(tmp, [sys.executable, "-I", "-B", str(Path(__file__).resolve()), tag+".so"])
            results[tag] = _check_rows(tag, output, cases, visible)
        output = _process(tmp, [os.getenv("LEAN", "lean"), "-t0", "-DwarningAsError=true",
                                "-Dlinter.unusedSimpArgs=false", "--run", "Differential.lean"],
                          "".join(requests).encode())
        results["lean"] = _check_rows("lean", output, cases, full)
    return dict(status="pass", cases=len(cases), by_function=dict(Counter(n for n,_ in cases)),
                fuel=FUEL, sha256=dict(results, cases=_sha(_encode(cases)), lean_driver=_sha(lean.encode()),
                                       source=_sha(source), harness=_sha(Path(__file__).read_bytes())))


if __name__ == "__main__":
    _worker(sys.argv[1])
