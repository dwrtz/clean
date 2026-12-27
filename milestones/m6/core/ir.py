"""Independent checker and executable reference semantics for the M6 JSON IR.

Each record argument expands into its fields. Each buffer is a separate region
of initialized 64-bit words. There are no pointer values in scalar expressions.
"""
import re

U64_MAX = (1 << 64) - 1
_IDENT = r"[A-Za-z_][A-Za-z_0-9]*"
_WORD = "u64"
_SCALARS = (_WORD, "bool")
_BUFFERS = ("ro", "rw")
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
    names = set()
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
    return result


def _op(node):
    _check(type(node) is dict and type(node.get("op")) is str and _word(node.get("at")),
           "expected operation with nonnegative byte offset")
    return node["op"]


def _kind(env, node, choices):
    name = node["name"]
    _check(type(name) is str and env.get(name) in choices,
           f"invalid operand {name!r} at {node['at']}")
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
        actual = _kind(env, node, _SCALARS)
        _check(node["name"] in assigned, f"uninitialized read at {at}")
    elif op == "load":
        shape("name", "index")
        _kind(env, node, _BUFFERS)
        _expr(node["index"], _WORD, env, assigned)
        actual = _WORD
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


def _block(body, ret, env, initial):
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
            _kind(env, node, ("rw",))
            _expr(node["index"], _WORD, env, assigned)
            _expr(node["value"], _WORD, env, assigned)
        elif op == "if":
            _shape(node, "at", "op", "cond", "yes", "no")
            _expr(node["cond"], "bool", env, assigned)
            yes, a = _block(node["yes"], ret, env, assigned)
            no, b = _block(node["no"], ret, env, assigned)
            falls = falls and (yes or no)
            assigned = a & b if yes == no else (a if yes else b)
        elif op == "while":
            _shape(node, "at", "op", "cond", "body")
            _expr(node["cond"], "bool", env, assigned)
            # The loop may run zero times. New assignments do not escape it.
            _block(node["body"], ret, env, assigned)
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
    _check(type(unit["schema"]) is int and unit["schema"] == 1, "invalid IR schema")
    names, contracts = set(), set()
    record = unit["record"]
    if record is not None:
        _shape(record, "name", "fields")
        _declare(names, record["name"])
        _check(dict(_decls(record["fields"], set(), (_WORD, *_BUFFERS))), "empty record")
    _check(_array(unit["functions"]), "empty function list")
    for fn in unit["functions"]:
        _shape(fn, "name", "contract", "ret", "params", "locals", "body")
        _declare(names, fn["name"])
        label = fn["contract"]
        _check(type(label) is str and re.fullmatch(rf"{_IDENT}(?:\.{_IDENT})*", label)
               and label not in contracts, "invalid or duplicate contract")
        contracts.add(label)
        _check(fn["ret"] in _SCALARS, "invalid return type")
        env = slots(unit, fn)
        try:
            falls, _ = _block(fn["body"], fn["ret"], env, set(env) - set(fn["locals"]))
        except RecursionError as exc:
            raise Invalid("IR nesting too deep") from exc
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
    if type(inputs) is not dict or set(inputs) != set(env) - set(locals_):
        raise Fault("expected exactly the flattened argument slots")
    state = {}
    buffers = set()
    for name, kind in env.items():
        value = inputs.get(name, 0)
        if kind in _BUFFERS:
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


def run(unit, fn_name, inputs: dict, fuel=10000):
    """Return (final flat state, scalar result). Inputs are never modified."""
    try:
        validate(unit)
    except Invalid as exc:
        raise Fault(str(exc)) from exc
    fn = next((f for f in unit["functions"] if f["name"] == fn_name), None)
    if fn is None or type(fuel) is not int or fuel < 0:
        raise Fault("invalid function or fuel")
    env = slots(unit, fn)
    state = _initial(env, fn["locals"], inputs)

    def access(node):
        name = node["name"]
        index = expr(node["index"])
        if index >= len(state[name]):
            raise Fault(f"out of bounds {name}[{index}] at {node['at']}")
        return state[name], index

    def expr(node):
        op = node["op"]
        if op == "lit": return node["value"]
        if op == "get": return state[node["name"]]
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
        return None

    try:
        result = block(fn["body"], fuel)
    except RecursionError as exc:
        raise Fault("execution nesting too deep") from exc
    if result is None:
        raise Fault("function fell through")
    return state, result
