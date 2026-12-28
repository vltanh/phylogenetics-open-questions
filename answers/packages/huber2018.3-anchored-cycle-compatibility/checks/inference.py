"""Infer common consequences of incomplete undirected binary level-1 quarnets."""

from argparse import ArgumentParser
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations, product
import json
from pathlib import Path


def cycle(a, b, c, d):
    return ("cycle", frozenset((frozenset((a,c)), frozenset((b,d)))))


def cut(a, b, c, d, left, right):
    return ("cut", frozenset(((frozenset((a,b)), left), (frozenset((c,d)), right))))


def deck(p):
    a,b,c,d = p
    choices = [cycle(a,b,c,d), cycle(a,c,b,d), cycle(a,b,d,c)]
    for row in [(a,b,c,d), (a,c,b,d), (a,d,b,c)]:
        choices.extend(cut(*row,i,j) for i,j in product((False,True),repeat=2))
    return choices


def triangle(q, triple):
    kind, groups = q
    return kind == "cycle" or any(flag and pair <= set(triple) for pair,flag in groups)


def implications():
    """Ground the published CL1, CL2 and CL3 rules on five labels."""
    for a,b,c,d,e in permutations(range(5)):
        for s,t,u in product((False,True),repeat=3):
            yield cut(a,b,c,d,s,t), cut(b,c,d,e,t,u), cut(a,b,c,e,s,t)
        for s in (False,True):
            for q in [cycle(a,c,e,b), cycle(a,c,b,e), cycle(a,e,c,b)]:
                yield cut(a,b,c,d,True,s), q, cut(a,e,c,d,True,s)
        yield cycle(a,b,c,d), cycle(e,a,c,d), cycle(a,b,d,e)


@cache
def legal_five():
    """Enumerate the consistent, closed tables on a five-taxon window."""
    panels = list(combinations(range(5),4))
    choices = [deck(p) for p in panels]
    position = {q:(i,j) for i,qs in enumerate(choices) for j,q in enumerate(qs)}
    assert len(position) == 75
    fire = defaultdict(set)
    for a,b,c in implications():
        x,y = sorted((position[a],position[b]))
        fire[x,y].add(position[c])

    def extend(prefix, required):
        i = len(prefix)
        if i == 5:
            yield prefix
            return
        for j,q in enumerate(choices[i]):
            if required.get(i,j) != j:
                continue
            pending = dict(required)
            pending[i] = j
            valid = True
            for k,v in enumerate(prefix):
                t = set(panels[i]) & set(panels[k])
                if triangle(q,t) != triangle(choices[k][v],t):
                    valid = False
                    break
                for slot, result in fire[(k,v),(i,j)]:
                    if pending.setdefault(slot,result) != result:
                        valid = False
                        break
                if not valid:
                    break
            if valid:
                yield from extend(prefix+(j,),pending)

    return tuple(extend((),{}))


def infer(n, fixed):
    """Return one dense completion and the common forced codes, or None."""
    if n < 4:
        raise ValueError("At least four taxa are required")
    universe = list(combinations(range(n),4))
    slots = {p:i for i,p in enumerate(universe)}
    if any(p not in slots or type(v) is not int or not 0 <= v < 15 for p,v in fixed.items()):
        raise ValueError("Invalid support or quarnet code")
    if n == 4:
        v = fixed.get(universe[0])
        return ((0 if v is None else v,), (v,))
    factors = [tuple(slots[p] for p in combinations(y,4)) for y in combinations(range(n),5)]
    last = {p:k for k,factor in enumerate(factors) for p in factor}
    initial = tuple(fixed.get(p) for p in universe)
    seen = set()
    live = ()
    states = {(): (initial,initial)}
    for k,indices in enumerate(factors):
        seen.update(indices)
        exposed = tuple(i for i in indices if i in live)
        retain = tuple(i for i in sorted(seen) if initial[i] is None and last[i] > k)
        candidates = defaultdict(list)
        for row in legal_five():
            extension = dict(zip(indices,row,strict=True))
            if all(initial[i] in (None,v) for i,v in extension.items()):
                candidates[tuple(extension[i] for i in exposed)].append(extension)
        next_states = {}
        for witness, common in states.values():
            lookup = tuple(witness[i] for i in exposed)
            for extension in candidates.get(lookup,()):
                new = list(witness)
                consensus = list(common)
                for i,v in extension.items():
                    new[i] = consensus[i] = v
                key = tuple(new[i] for i in retain)
                if key in next_states:
                    first,old = next_states[key]
                    consensus = [x if x == y else None for x,y in zip(old,consensus,strict=True)]
                    next_states[key] = first, tuple(consensus)
                else:
                    next_states[key] = tuple(new), tuple(consensus)
        if not next_states:
            return None
        states, live = next_states, retain
    return states[()]


def encode(row, slots):
    if set(row) == {"cycle"}:
        values = row["cycle"]
        if not isinstance(values,list) or len(values) != 4:
            raise ValueError("A cycle needs four labels in circular order")
        tags = ()
    elif set(row) == {"cut","triangles"}:
        pairs = row["cut"]
        tags = row["triangles"]
        if (not isinstance(pairs,list) or len(pairs) != 2 or
                any(not isinstance(p,list) or len(p) != 2 for p in pairs) or
                not isinstance(tags,list) or len(tags) != 2 or
                any(type(t) is not bool for t in tags)):
            raise ValueError("A cut needs two pairs and two Boolean triangle flags")
        values = pairs[0]+pairs[1]
    else:
        raise ValueError("Expected a cyclic order or a split with triangle flags")
    if len(set(values)) != 4 or not set(values) <= slots.keys():
        raise ValueError("Each quarnet needs four distinct listed labels")
    labels = [slots[x] for x in values]
    p = tuple(sorted(labels))
    q = cut(*labels,*tags) if tags else cycle(*labels)
    return p, deck(p).index(q)


def decode(p, index, taxa):
    a,b,c,d = (taxa[i] for i in p)
    if index < 3:
        return {"cycle":[[a,b,c,d],[a,c,b,d],[a,b,d,c]][index]}
    pairs, flags = divmod(index-3,4)
    return {"cut":[[[a,b],[c,d]],[[a,c],[b,d]],[[a,d],[b,c]]][pairs],
            "triangles":[bool(flags & 2),bool(flags & 1)]}


def solve(data):
    taxa = data["taxa"]
    slots = {x:i for i,x in enumerate(taxa)}
    if len(slots) != len(taxa):
        raise ValueError("Taxon labels must be distinct")
    fixed = {}
    for row in data["quarnets"]:
        p,i = encode(row,slots)
        if fixed.setdefault(p,i) != i:
            return {"compatible":False}
    result = infer(len(taxa),fixed)
    if result is None:
        return {"compatible":False}
    witness, common = result
    supports = list(combinations(range(len(taxa)),4))
    return {"compatible": True,
            "forced": [decode(p,i,taxa) for p,i in zip(supports,common,strict=True) if i is not None],
            "completion": [decode(p,i,taxa) for p,i in zip(supports,witness,strict=True)]}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("instance",type=Path)
    args = parser.parse_args()
    print(json.dumps(solve(json.loads(args.instance.read_text())),indent=2))
