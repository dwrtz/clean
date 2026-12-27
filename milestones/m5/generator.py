"""Build only variants in the reviewed Ring.v1 grammar."""
from pathlib import Path
import textwrap

BASE_SOURCE = Path(__file__).resolve().parent/"baseline/ring.c"
FREE = """    if (r->data != NULL)
        release32(r->data);
"""


def generate(mask: bool, split: bool, cutoff: int, release: bool=True) -> bytes:
    if not (type(mask) is type(split) is type(release) is bool and type(cutoff) is int
            and ((split and 1<=cutoff<=65536) or (not split and cutoff==0))):
        raise ValueError("unsupported ring parameters")
    text=BASE_SOURCE.read_text()
    if not release:
        i=text.rindex(FREE)
        text=text[:i]+text[i+len(FREE):]
    if split:
        for count,start,linear,write in (("r->len","r->head","p",False),
                                         ("n","tail","src",True),("n","r->head","dst",False)):
            at=text.index(f"    for (size_t i = 0; i < {count}; ++i)\n" +
                          ("        r->data[(tail" if write else f"        {linear}[i]"))
            end=text.index(";\n",text.index("++i)",at))+1
            direction=lambda a,b: (a+", "+b if write else b+", "+a)
            front=direction("r->data + "+start,linear)
            rest=direction("r->data",linear+" + first")
            fragment=f"""    if ({count} >= {cutoff}) {{
        size_t first = r->cap - {start};
        if (first > {count})
            first = {count};
        __builtin_memcpy({front}, first * sizeof(uint32_t));
        if ({count} > first)
            __builtin_memcpy({rest}, ({count} - first) * sizeof(uint32_t));
    }} else {{
{textwrap.indent(text[at:end],"    ")}
    }}"""
            text=text[:at]+fragment+text[end:]
    if mask:
        text=text.replace("% r->cap","& (r->cap - 1)")
    return text.encode("ascii")

BASE = (False,False,0)


def space(policy):
    return [BASE, (True,False,0)] + [
        (mask,True,cutoff) for mask in (False,True) for cutoff in policy["cutoffs"]]


def initial(policy,seed):
    import random
    rng=random.Random(seed)
    # Explore masking alone, unconditional split copies and random hybrid cutoffs.
    items=[(True,False,0),(True,True,1)]
    for k in rng.sample(policy["cutoffs"][1:],policy["explore"]-2):
        items.append((rng.choice([False,True]),True,k))
    rng.shuffle(items)
    return items


def neighbor(policy,seed,seen,winner):
    import random
    rng=random.Random((seed << 8)+len(seen))
    rank={x:i for i,x in enumerate([*policy["cutoffs"],0])}
    def distance(g):
        return abs(rank[g[2]]-rank[winner[2]])+int(g[0]!=winner[0])
    remaining=[g for g in space(policy) if g not in seen and g!=BASE]
    d=min(map(distance,remaining))
    return rng.choice([g for g in remaining if distance(g)==d])
