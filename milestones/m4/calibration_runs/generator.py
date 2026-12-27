"""Bounded adaptive C generator. Its input is data, never executable agent code."""
from itertools import product
import random
import textwrap

LOOP = 2**64 - 1
BASE = (LOOP, False, False)
ELEMENTS = """    size_t i = 0;
    while (i < v->len) {
        p[i] = v->data[i];
        i++;
    }"""
BULK = """    if (v->len != 0)
        __builtin_memcpy(p, v->data, v->len * sizeof(uint32_t));"""


def generate(original, gene):
    k, split, hint = gene
    if not (type(k) is int and (0 <= k < 2**31 or k == LOOP)
            and type(split) is bool and type(hint) is bool):
        raise ValueError("invalid candidate parameters")
    c = original.decode("ascii")
    if c.count(ELEMENTS) != 1:
        raise ValueError("missing baseline copy")
    if k != LOOP:
        replace = BULK
        if k:
            replace = (f"    if (v->len >= {k}) {{\n" + textwrap.indent(BULK, "    ") +
                       "\n    } else {\n" + textwrap.indent(ELEMENTS, "    ") + "\n    }")
        c = c.replace(ELEMENTS, replace)
    if split:
        c = c.replace("bool vec_reserve(", "__attribute__((noinline))\nbool vec_reserve(")
    if hint:
        c = c.replace("if (v->len == v->cap)", "if (__builtin_expect(v->len == v->cap, 0))")
    return c.encode("ascii")


def space(policy):
    return list(product(policy["cutoffs"], (False, True), (False, True)))


def initial(policy, seed):
    rng = random.Random(seed)
    choices = space(policy)
    choices.remove(BASE)
    # Explore both extremes, then several distinct mixed strategies.
    start = [rng.choice([g for g in choices if g[0] == k]) for k in (LOOP, 0)]
    for k in rng.sample(policy["cutoffs"][1:-1], policy["explore"]-2):
        start.append(rng.choice([g for g in choices if g[0] == k]))
    rng.shuffle(start)
    return start


def neighbor(policy, seed, seen, winner):
    """Move one step in threshold space, or flip one compiler hint."""
    rng = random.Random((seed << 8) + len(seen))
    cuts = policy["cutoffs"]
    def distance(g):
        return (abs(cuts.index(g[0]) - cuts.index(winner[0]))
                + int(g[1] != winner[1]) + int(g[2] != winner[2]))
    remaining = [g for g in space(policy) if g not in seen and g != BASE]
    best = min(map(distance, remaining))
    return rng.choice([g for g in remaining if distance(g) == best])
