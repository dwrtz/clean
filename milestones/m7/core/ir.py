"""Independent checker and executable reference semantics for M6/M7 JSON IR.

Each record argument expands into its fields. Each buffer is a separate region
of initialized 64-bit words. Schema 2 also tracks object identities across
allocation, borrow, release and transfer. Pointers are never scalar numbers.
"""
import re

U64_MAX = (1 << 64) - 1
_IDENT = r"[A-Za-z_][A-Za-z_0-9]*"
_WORD = "u64"
_SCALARS = (_WORD, "bool")
_BUFFERS = ("ro", "rw")
_PTRS = ("fresh", "alias")
_HEAP = ("owner", *_PTRS)
_PRIMITIVES = ("cl_alloc", "cl_free", "cl_copy")
_ARITH = ("+", "-", "*", "/", "%")
_COMPARE = ("<", ">", "<=", ">=", "==", "!=")


class Invalid(ValueError):
    """Malformed or ill-typed IR."""


class Fault(ValueError):
    """Invalid invocation, exhausted fuel or undefined execution."""


def _check(ok, message):
    if not ok:
        raise Invalid(message)


def _word(value):
    return type(value) is int and 0 <= value <= U64_MAX


def _shape(obj, *fields):
    _check(type(obj) is dict and set(obj) == set(fields),
           f"expected object with keys {fields}")


def _array(values):
    _check(type(values) is list, "expected a list")
    return values


def _ident(value):
    _check(type(value) is str and re.fullmatch(_IDENT, value), "invalid identifier")
    return value


def _declare(names, name):
    _check(_ident(name) not in names, f"duplicate declaration of {name}")
    names.add(name)


def _decls(items, names, kinds):
    for item in _array(items):
        _shape(item, "name", "type")
        _declare(names, item["name"])
        _check(item["type"] in kinds, f"invalid declaration type for {item['name']}")
        yield item["name"], item["type"]


def slots(unit, fn):
    """Ordered mapping of flattened argument slots followed by local slots."""
    names = set(_PRIMITIVES) if unit["schema"] == 2 else set()
    result = {}
    for name, kind in _decls(fn["params"], names, (_WORD, *_BUFFERS, "record")):
        if kind == "record":
            record = unit["record"]
            _check(record is not None, "record argument without record declaration")
            for field in record["fields"]:
                result[name + "." + field["name"]] = field["type"]
        else:
            result[name] = kind
    for name in _array(fn["locals"]):
        _declare(names, name)
        result[name] = _WORD
    if unit["schema"] == 2:
        _check(sum(p["type"] == "record" for p in fn["params"]) == 1,
               "expected one record parameter")
        result.update(_decls(fn["ptrs"], names, _PTRS))
        _check(list(result.values()).count("fresh") <= 1, "multiple fresh pointers")
    return result


def _op(node):
    _check(type(node) is dict and type(node.get("op")) is str and _word(node.get("at")),
           "expected operation with nonnegative byte offset")
    return node["op"]


def _kind(env, node, choices, assigned=None, key="name"):
    name = node[key]
    _check(type(name) is str and env.get(name) in choices,
           f"invalid operand {name!r} at {node['at']}")
    if assigned is not None:
        _check(name in assigned, f"uninitialized read at {node['at']}")
    return env[name]


def _expr(node, expected, env, assigned):
    op = _op(node)
    at = node["at"]

    def shape(*keys):
        _shape(node, "at", "op", "type", *keys)

    if op == "lit":
        shape("value")
        value = node["value"]
        actual = "bool" if type(value) is bool else _WORD
        _check(actual == "bool" or _word(value), f"invalid literal at {at}")
    elif op == "get":
        shape("name")
        actual = _kind(env, node, _SCALARS, assigned)
    elif op == "load":
        shape("name", "index")
        _kind(env, node, (*_BUFFERS, *_HEAP), assigned)
        _expr(node["index"], _WORD, env, assigned)
        actual = _WORD
    elif op in ("null", "nonnull"):
        shape("name")
        _kind(env, node, ("fresh",), assigned)
        actual = "bool"
    elif op == "!":
        shape("a")
        _expr(node["a"], "bool", env, assigned)
        actual = "bool"
    elif op in (*_ARITH, *_COMPARE, "&&", "||"):
        shape("a", "b")
        operand = "bool" if op in ("&&", "||") else _WORD
        _expr(node["a"], operand, env, assigned)
        _expr(node["b"], operand, env, assigned)
        actual = _WORD if op in _ARITH else "bool"
    else:
        raise Invalid(f"unknown expression {op!r} at {at}")
    _check(actual == node["type"] == expected, f"type mismatch at {at}, expected {expected}")


def _block(body, ret, env, initial, declarations, in_loop=False):
    """Track definite assignment along paths that can still fall through."""
    assigned = set(initial)
    falls = True
    for node in _array(body):
        op = _op(node)
        if op == "set":
            _shape(node, "at", "op", "name", "value")
            kind = _kind(env, node, _SCALARS)
            _expr(node["value"], kind, env, assigned)
            assigned.add(node["name"])
        elif op == "store":
            _shape(node, "at", "op", "name", "index", "value")
            _kind(env, node, ("rw", "owner", "fresh"), assigned)
            _expr(node["index"], _WORD, env, assigned)
            _expr(node["value"], _WORD, env, assigned)
        elif op in ("alloc", "borrow"):
            _shape(node, "at", "op", "name", "size" if op == "alloc" else "src")
            if op == "alloc":
                _check(not in_loop, "allocation in loop")
                _kind(env, node, ("fresh",))
                _expr(node["size"], _WORD, env, assigned)
            else:
                _kind(env, node, ("alias",))
                _kind(env, node, ("owner",), assigned, "src")
            declarations.append(node["name"])
            assigned.add(node["name"])
        elif op in ("free", "clear"):
            _shape(node, "at", "op", "name")
            _kind(env, node, ("owner",), assigned)
        elif op == "copy":
            _shape(node, "at", "op", "name", "src", "size")
            _kind(env, node, ("fresh",), assigned)
            _kind(env, node, ("owner",), assigned, "src")
            _expr(node["size"], _WORD, env, assigned)
        elif op == "move":
            _shape(node, "at", "op", "name", "src")
            _kind(env, node, ("owner",), assigned)
            _kind(env, node, ("fresh",), assigned, "src")
        elif op == "if":
            _shape(node, "at", "op", "cond", "yes", "no")
            _expr(node["cond"], "bool", env, assigned)
            yes, a = _block(node["yes"], ret, env, assigned, declarations, in_loop)
            no, b = _block(node["no"], ret, env, assigned, declarations, in_loop)
            falls = falls and (yes or no)
            assigned = a & b if yes == no else (a if yes else b)
        elif op == "while":
            _shape(node, "at", "op", "cond", "body")
            _expr(node["cond"], "bool", env, assigned)
            # The loop may run zero times. New assignments do not escape it.
            _block(node["body"], ret, env, assigned, declarations, True)
        elif op == "return":
            _shape(node, "at", "op", "value")
            _expr(node["value"], ret, env, assigned)
            falls = False
        else:
            raise Invalid(f"unknown statement {op!r} at {node['at']}")
    return falls, assigned


def validate(unit: dict) -> None:
    """Reject unrecognized data, invalid declarations, type errors and fall-through."""
    _shape(unit, "schema", "record", "functions")
    _check(type(unit["schema"]) is int and unit["schema"] in (1, 2), "invalid IR schema")
    owned = unit["schema"] == 2
    names, contracts = set(), set()
    record = unit["record"]
    if owned:
        names.update(_PRIMITIVES)
        _check(record is not None, "missing record")
    if record is not None:
        _shape(record, "name", "fields")
        _declare(names, record["name"])
        kinds = (_WORD, "owner") if owned else (_WORD, *_BUFFERS)
        fields = dict(_decls(record["fields"], set(), kinds))
        _check(fields, "empty record")
        if owned:
            _check(list(fields.values()).count("owner") == 1, "expected one owner field")
    _check(_array(unit["functions"]), "empty function list")
    for fn in unit["functions"]:
        extra = ("ptrs",) if owned else ()
        _shape(fn, "name", "contract", "ret", "params", "locals", "body", *extra)
        _declare(names, fn["name"])
        label = fn["contract"]
        _check(type(label) is str and re.fullmatch(rf"{_IDENT}(?:\.{_IDENT})*", label)
               and label not in contracts, "invalid or duplicate contract")
        contracts.add(label)
        _check(fn["ret"] in _SCALARS, "invalid return type")
        env = slots(unit, fn)
        ptrs = [p["name"] for p in fn.get("ptrs", [])]
        declarations = []
        try:
            args = set(env) - set(fn["locals"]) - set(ptrs)
            falls, _ = _block(fn["body"], fn["ret"], env, args, declarations)
        except RecursionError as exc:
            raise Invalid("IR nesting too deep") from exc
        _check(declarations == ptrs, "pointer declarations differ from source order")
        _check(not falls, f"{fn['name']} may fall through")


def _binary(op, a, b, at):
    if op == "==": return a == b
    if op == "!=": return a != b
    if op == "<": return a < b
    if op == "<=": return a <= b
    if op == ">": return a > b
    if op == ">=": return a >= b
    if op in ("/", "%") and not b:
        raise Fault(f"zero divisor at {at}")
    if op == "+": result = a + b
    elif op == "-": result = a - b
    elif op == "*": result = a * b
    elif op == "/": result = a // b
    elif op == "%": result = a % b
    else: raise Fault(f"unknown binary operation at {at}")
    if not _word(result):
        raise Fault(f"u64 arithmetic outside range at {at}")
    return result


def _initial(env, locals_, inputs):
    params = {k for k, ty in env.items() if ty not in _PTRS} - set(locals_)
    if type(inputs) is not dict or set(inputs) != params:
        raise Fault("expected exactly the flattened argument slots")
    state = {}
    buffers = set()
    for name, kind in env.items():
        if kind in _PTRS:
            continue
        value = inputs.get(name, 0)
        if kind in (*_BUFFERS, "owner"):
            if type(value) is not list or not all(map(_word, value)):
                raise Fault(f"invalid buffer {name}")
            if id(value) in buffers:
                raise Fault(f"aliased buffer {name}")
            buffers.add(id(value))
            state[name] = value.copy()
        elif _word(value):
            state[name] = value
        else:
            raise Fault(f"invalid u64 argument {name}")
    return state


class _Heap:
    """Zero is NULL. None denotes an invalidated pointer, never a null one.

    Borrows retain a generation number independently of changes to the owner.
    Only the live map holds the word arrays corresponding to allocated blocks.
    """
    def __init__(self, owner, state, epoch, permit):
        words = state[owner]
        self.owner = owner
        self.permit = permit
        self.released = epoch
        self.issued = epoch + bool(words)
        self.live = {self.issued: words} if words else {}
        self.refs = {owner: self.issued if words else 0}
        self.pending = None

    def ref(self, name):
        generation = self.refs.get(name)
        if generation != 0 and generation not in self.live:
            raise Fault(f"dead pointer {name}")
        return generation

    def words(self, name):
        generation = self.ref(name)
        if generation == 0:
            raise Fault(f"null pointer {name}")
        return self.live[generation]

    def step(self, node, expr):
        op, name = node["op"], node["name"]
        if op == "alloc":
            count = expr(node["size"])
            if not 0 < count <= U64_MAX // 8:
                raise Fault("invalid allocation size")
            if not self.permit:
                self.refs[name] = 0
                return
            # An interpreter resource limit, separate from language bounds.
            if count > 1 << 20:
                raise Fault("allocation exceeds interpreter materialization limit")
            self.issued += 1
            self.live[self.issued] = [0] * count
            self.pending = self.refs[name] = self.issued
        elif op == "borrow":
            self.refs[name] = self.ref(node["src"])
        elif op == "free":
            generation = self.ref(name)
            if generation:
                del self.live[generation]
                self.released += 1
                self.refs[name] = None
        elif op == "clear":
            if self.refs[name] not in (None, 0):
                raise Fault("clearing a live owner")
            self.refs[name] = 0
        elif op == "move":
            src = node["src"]
            generation = self.ref(src)
            if self.refs[name] not in (None, 0) or not generation or generation != self.pending:
                raise Fault("invalid ownership transfer")
            self.refs[name] = generation
            self.pending = self.refs[src] = None
        elif op == "copy":
            count = expr(node["size"])
            dst = self.words(name)
            src = self.live.get(self.ref(node["src"]), [])
            if count > min(len(dst), len(src)):
                raise Fault("out of bounds copy")
            dst[:count] = src[:count]
        else:
            raise Fault("unknown heap operation")

    def finish(self, state):
        owner = self.ref(self.owner)
        if self.pending is not None:
            raise Fault("unclaimed allocation")
        if set(self.live) != ({owner} if owner else set()) or self.issued != self.released + len(self.live):
            raise Fault("unbalanced or unreachable allocation")
        state[self.owner] = self.live.get(owner, [])
        state["$issued"] = self.issued
        state["$released"] = self.released
        state["$live"] = sorted(self.live)


def run(unit, fn_name, inputs: dict, fuel=10000, permit=True, epoch=0):
    """Return (final flat state, scalar result). Inputs are never modified."""
    try:
        validate(unit)
    except Invalid as exc:
        raise Fault(str(exc)) from exc
    fn = next((f for f in unit["functions"] if f["name"] == fn_name), None)
    if fn is None or type(fuel) is not int or fuel < 0:
        raise Fault("invalid function or fuel")
    if type(permit) is not bool or type(epoch) is not int or epoch < 0:
        raise Fault("invalid permit or epoch")
    env = slots(unit, fn)
    state = _initial(env, fn["locals"], inputs)
    heap = None
    if unit["schema"] == 2:
        owner = next(k for k, ty in env.items() if ty == "owner")
        heap = _Heap(owner, state, epoch, permit)

    def access(node):
        name = node["name"]
        index = expr(node["index"])
        data = heap.words(name) if env[name] in _HEAP else state[name]
        if index >= len(data):
            raise Fault(f"out of bounds {name}[{index}] at {node['at']}")
        return data, index

    def expr(node):
        op = node["op"]
        if op == "lit": return node["value"]
        if op == "get": return state[node["name"]]
        if op in ("null", "nonnull"):
            return (heap.ref(node["name"]) == 0) == (op == "null")
        if op == "load":
            data, index = access(node)
            return data[index]
        a = expr(node["a"])
        if op == "!": return not a
        if op == "&&": return a and expr(node["b"])
        if op == "||": return a or expr(node["b"])
        return _binary(op, a, expr(node["b"]), node["at"])

    def block(body, depth):
        # Fuel bounds loop unfolding along a path in the Lean semantics.
        # Sibling commands each get the caller's full depth.
        for node in body:
            op = node["op"]
            if op == "return":
                return expr(node["value"])
            if op == "set":
                state[node["name"]] = expr(node["value"])
            elif op == "store":
                data, index = access(node)
                data[index] = expr(node["value"])
            elif op == "if":
                result = block(node["yes"] if expr(node["cond"]) else node["no"], depth)
                if result is not None:
                    return result
            elif op == "while":
                remaining = depth
                while True:
                    if not remaining:
                        raise Fault(f"out of fuel at {node['at']}")
                    remaining -= 1
                    if not expr(node["cond"]):
                        break
                    result = block(node["body"], remaining)
                    if result is not None:
                        return result
            else:
                heap.step(node, expr)
        return None

    try:
        result = block(fn["body"], fuel)
    except RecursionError as exc:
        raise Fault("execution nesting too deep") from exc
    if result is None:
        raise Fault("function fell through")
    if heap is not None:
        heap.finish(state)
    return state, result
