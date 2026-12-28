"""Exact topology proposals and short routes on simple binary phylogenetic networks."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
import json

from local_walk import (ROOT, TREE, RETIC, attach, detach, is_acyclic,
                        marked_codes, neighborhoods, simple_seed)

TAIL, HEAD, PLUS, MINUS = range(4)


def automorphisms(kinds, arcs):
    """For a simple network the numbered cuts giving a fixed code form a free orbit."""
    codes = Counter(marked_codes(kinds, arcs))
    return codes[min(codes)]


def horizontal(kinds, arcs, mode, cross, target):
    """Prune one endpoint and reattach at a distinct original edge."""
    u, v = cross
    moving = u if mode == TAIL else v
    if kinds[moving] != (TREE if mode == TAIL else RETIC) or moving in target:
        return None
    (p,) = (a for a, b in arcs if b == moving and (a, b) != cross)
    (c,) = (b for a, b in arcs if a == moving and (a, b) != cross)
    a, b = target
    rest = tuple(e for e in arcs if moving not in e and e != target)
    out = rest + ((p, c), (a, moving), (moving, b), cross)
    if len(set(out)) == len(arcs) and is_acyclic(kinds, out):
        return out
    return None


def propose(kinds, arcs, bound, mode, i, j=0):
    rank = kinds.count(RETIC)
    if mode in (TAIL, HEAD):
        out = horizontal(kinds, arcs, mode, arcs[i], arcs[j])
        if out is not None:
            return kinds, out
    if mode == PLUS and rank < bound and i != j:
        expanded = kinds + (TREE, RETIC)
        out = attach(arcs, len(kinds), len(kinds) + 1, i, j)
        if is_acyclic(expanded, out):
            return expanded, out
    if mode == MINUS:
        t, h = arcs[i]
        if kinds[t] == TREE and kinds[h] == RETIC:
            out, _, _ = detach(arcs, t, h)
            if len(set(out)) == len(out):
                keep = [v for v in range(len(kinds)) if v not in (t, h)]
                index = {v: i for i, v in enumerate(keep)}
                return tuple(kinds[v] for v in keep), tuple((index[u], index[v]) for u, v in out)
    return kinds, arcs


def raw_proposals(kinds, arcs, bound, mode):
    m = len(arcs)
    for choices in product(range(m), repeat=1 if mode == MINUS else 2):
        yield propose(kinds, arcs, bound, mode, *choices)


def one_step(kinds, arcs, bound, vertical, rng):
    """Uniform target. Choose a move type uniformly, with rSPR split in half."""
    mode = rng.choice((TAIL, HEAD, PLUS, PLUS, MINUS, MINUS) if vertical else (TAIL, HEAD))
    m = len(arcs)
    candidate = propose(kinds, arcs, bound, mode, rng.randrange(m), rng.randrange(m))
    if candidate == (kinds, arcs):
        return candidate
    ratio = Fraction(automorphisms(*candidate), automorphisms(kinds, arcs))
    if mode == PLUS:
        ratio *= Fraction(m * m, m + 3)
    if mode == MINUS:
        ratio *= Fraction(m, (m - 3) ** 2)
    if rng.randrange(ratio.denominator) < ratio.numerator:
        return candidate
    return kinds, arcs


def topological(kinds, arcs):
    parents, children = neighborhoods(kinds, arcs)
    incoming = [len(row) for row in parents]
    order = [0]
    for u in order:
        for v in children[u]:
            incoming[v] -= 1
            if incoming[v] == 0:
                order.append(v)
    return order


def ladder_path(kinds, arcs):
    """Yield the rSPR edits building a ladder above a tree with leaf 0 set aside."""
    a, b = kinds.index((3, 0)), kinds.index((3, 1))
    parents, children = neighborhoods(kinds, arcs)

    def edit(mode, cross, target):
        nonlocal arcs, parents, children
        out = horizontal(kinds, arcs, mode, cross, target)
        if out is None:
            raise ValueError((kinds, arcs, mode, cross, target))
        arcs = out
        parents, children = neighborhoods(kinds, arcs)
        return mode, cross, target, arcs

    while kinds[parents[a][0]] == RETIC:
        h = parents[a][0]
        v = next(x for x in parents[h] if x != parents[b][0])
        yield edit(HEAD, (v, h), (parents[b][0], b))
    t = parents[a][0]
    p = parents[t][0]
    if p != 0:
        c = next(x for x in children[t] if x != a)
        if c in children[p]:
            if parents[p] != [0]:
                yield edit(TAIL, (p, c), (0, children[0][0]))
            elif children[c] == [b]:
                return
            else:
                yield edit(HEAD, (t, c), (parents[b][0], b))
        yield edit(TAIL, (t, a), (0, children[0][0]))

    right = children[0][0]
    committed = set()
    pending = None
    for _ in range(kinds.count(RETIC)):
        if pending is None:
            order = topological(kinds, arcs)
            t, h = next((t, h) for t in order if kinds[t] == TREE
                        for h in children[t] if kinds[h] == RETIC and h not in committed)
            yield edit(TAIL, (t, h), (parents[a][0], a))
        else:
            t, h = pending
        pending = None
        q = next(x for x in parents[h] if x != t)
        d = children[h][0]
        if d in children[q]:
            yield edit(TAIL, (q, d), (parents[a][0], a))
            pending = q, d
        if right not in parents[h]:
            stem = next(x for x in children[right] if x != t)
            yield edit(HEAD, (t, h), (right, stem))
        committed.add(h)
        right = h


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("leaves", type=int)
    parser.add_argument("rank", type=int, help="starting rank")
    parser.add_argument("steps", type=int)
    parser.add_argument("--max-rank", type=int, help="enable vertical edits up to this rank")
    parser.add_argument("--seed", type=int, default=12345)
    args = parser.parse_args()
    bound = args.rank if args.max_rank is None else args.max_rank
    if args.leaves < 2 or min(args.rank, args.steps) < 0 or bound < args.rank:
        parser.error("Require n >= 2, 0 <= rank <= max-rank and steps >= 0")
    kinds, arcs = simple_seed(args.leaves, args.rank)
    rng = Random(args.seed)
    for _ in range(args.steps):
        kinds, arcs = one_step(kinds, arcs, bound, args.max_rank is not None, rng)
    print(json.dumps({"kinds": kinds, "arcs": arcs, "rank": kinds.count(RETIC)}))


if __name__ == "__main__":
    main()
