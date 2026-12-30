"""Counterexample-guided byte circuit search and pass scheduling.

This module sees only the scalar graph and previously refuted values. It
never receives evaluation inputs, the owner's Lean module or a benchmark ID.
"""
import itertools
from functools import lru_cache
from ir import X, ZERO, children, postorder, map_args, replace, lower, check

# Start with a sparse set of points to make hypotheses inexpensive. On
# refutation, prioritize the witness and cover the entire finite domain.
PROBES = (0, 1, 31, 64, 127, 128, 191, 254, 255)
OPS = dict(lt=lambda x,y:x<y, le=lambda x,y:x<=y, eq=lambda x,y:x==y, ne=lambda x,y:x!=y,
           ge=lambda x,y:x>=y, gt=lambda x,y:x>y, sub=lambda x,y:(x-y)&255,
           add=lambda x,y:(x+y)&255, mul=lambda x,y:(x*y)&255, band=int.__and__,
           bor=int.__or__, xor=int.__xor__, lo=min, hi=max)
COMMUTES = {"eq", "ne", "add", "mul", "band", "bor", "xor", "lo", "hi"}


def cost(expr):
    return sum(bool(children(e)) for e in postorder(expr))


def signature(expr, domain):
    op = expr[0]
    if op == "load":
        return bytes(domain)
    if op == "lit":
        return bytes([expr[1]])*len(domain)
    inputs = [signature(t, domain) for t in children(expr)]
    if op == "pick":
        return bytes(a if c else b for c,a,b in zip(*inputs))
    return bytes(map(OPS[op], *inputs))


def constants(target):
    literals = sorted({t[1] for t in postorder(target) if t[0] == "lit"})
    # Derive immediate operands from the problem, including wrapped distances.
    cs = [0,1,255,*literals]
    for a in literals:
        cs.extend([(a-1)&255,(a+1)&255])
    for a,b in itertools.permutations(literals,2):
        cs.extend([(a-b)&255,(a-b+1)&255,(a-b-1)&255])
    return list(dict.fromkeys(cs))[:32]


@lru_cache(maxsize=256)
def synthesize(target, domain):
    """Bottom-up enumeration modulo equal sample signatures.

    Search all binary trees through cost two and then both combinations
    of two one-operation trees. Only strictly smaller trees are accepted.
    """
    want = signature(target, domain)
    seen, leaves = set(), []
    for t in (X, *(("lit", k) for k in constants(target))):
        sig = signature(t,domain)
        if sig == want:
            return t
        if sig not in seen:
            seen.add(sig)
            leaves.append((t,sig))
    one = []
    for level in range(1, min(cost(target), 4)):
        left = leaves if level == 1 else one
        right = one if level == 3 else leaves
        for a,av in left:
            for b,bv in right:
                if level == 1 and a != X and b != X:
                    continue
                for name,fn in OPS.items():
                    if level != 2 and name in COMMUTES and a > b:
                        continue
                    # For the final level only the exact target matters.
                    if level == 3 and fn(av[0],bv[0]) != want[0]:
                        continue
                    sig = bytes(map(fn,av,bv))
                    if sig == want:
                        return (name,a,b)
                    if level == 1 and sig not in seen:
                        seen.add(sig)
                        one.append(((name,a,b),sig))
                    if level == 2 and name not in COMMUTES and bytes(map(fn,bv,av)) == want:
                        return (name,b,a)
    return target


def abstract(expr, subject):
    if expr == subject:
        return X
    if expr[0] in ("load", "delay"):
        raise ValueError("independent input")
    return map_args(expr, lambda child: abstract(child, subject))


def contexts(t):
    # A shared expression may itself include several loads and delays.
    for sub in dict.fromkeys(postorder(t)):
        if t == sub or sub[0] == "lit":
            continue
        try:
            yield sub, abstract(t,sub)
        except ValueError:
            pass


def structural(t):
    op = t[0]
    if op == "pick" and t[3] == ZERO and t[2][0] == "pick" and t[2][3] == ZERO:
        c, d, x = t[1], t[2][1], t[2][2]
        return ("push",c,d,x), ("pick",("band",("ne",c,ZERO),("ne",d,ZERO)),x,ZERO)
    if op in OPS and OPS[op](0,0) == 0:
        a,b = t[1:]
        if a[0] == b[0] == "pick" and a[1] == b[1] and a[3] == b[3] == ZERO:
            return ("merge", op, a[1], a[2], b[2]), ("pick",a[1],(op,a[2],b[2]),ZERO)


def rewrite(outputs, examples):
    domain = PROBES if not examples else tuple(dict.fromkeys([*examples,*range(256)]))
    current, steps = list(outputs), []
    # Every structural rewrite eliminates a selection. Unary synthesis
    # strictly decreases operation count and can introduce no selections.
    while True:
        terms = list(dict.fromkeys(x for _,t in current for x in postorder(t) if children(x)))
        for t in reversed(terms):
            pair = structural(t)
            if pair:
                rule, new = pair
                break
        else:
            best = None
            for t in terms:
                for subject, unary in contexts(t):
                    if cost(unary) < 1:
                        continue
                    replacement = synthesize(unary, domain)
                    if replacement == unary:
                        continue
                    new = replace(replacement, X, subject)
                    savings = cost(t)-cost(new)
                    if savings > 0 and (best is None or savings > best[0]):
                        best = (savings,t,new,("unary",subject,unary,replacement))
            if best is None:
                return current, steps
            _,t,new,rule = best
        current = [(m,replace(x,t,new)) for m,x in current]
        steps.append(rule)


def schedule(outputs, allow_guards, pressure):
    """Find an ordered partition by dynamic programming over all cut points."""
    best = [(0, [])]
    for end in range(1, len(outputs)+1):
        choices = []
        for start in range(end):
            group = outputs[start:end]
            block = lower(group)
            code = block.code
            # Contiguous fusion removes passes and shares subtrees but can
            # introduce many live registers. Compare the two costs.
            weight = 8 + len(code) + sum(x[0]=="load" for x in code)
            weight += pressure * max(0, len(code)-12)**2
            if allow_guards and all(m != "minimum" and t[0]=="pick" and t[3]==ZERO
                                    and t[1]==group[0][1][1] for m,t in group):
                try:
                    guarded = lower(group, predicate=group[0][1][1])
                except ValueError:
                    pass
                else:
                    weight -= max(1,len(guarded.code)-guarded.guard-1)
                    block = guarded
            choices.append((best[start][0]+weight, best[start][1]+[block]))
        best.append(min(choices, key=lambda pair: pair[0]))
    return best[-1][1]


def propose(program, examples):
    """Build programs from the input trees. No catalog of C kernels."""
    outputs = [out for b in program for out in b.outputs()]
    changed, edits = rewrite(outputs,examples)
    fused = schedule(changed,False,0)
    proposals = []
    for variant, graph, rules in (("synthesized",fused,edits),
                                  ("pushed",schedule(changed,True,1),edits),
                                  ("shared",schedule(outputs,False,0),[]),
                                  ("independent",[lower([o]) for o in changed],edits)):
        if graph not in [g for _,g,_ in proposals]:
            check([o for b in graph for o in b.outputs()] == (changed if rules else outputs),
                  "scheduler changed output order")
            proposals.append((variant,graph,rules))
    return proposals
