"""Split a dense positive triplet table into induced instances.

Input JSON: {"taxa": [...], "triplets": [[x,y,z], ...]} with [x,y,z]
meaning xy|z. Labels must be distinct integers. Output contains the local
tables, a width bound and, for width at most three, an optimal network.
"""
from itertools import combinations
import json
import sys


def cell_key(a, b, c):
    return tuple(sorted((a, b, c)))


def read_table(taxa, triples):
    if len(taxa) < 2 or len(set(taxa)) != len(taxa) or not all(type(x) is int for x in taxa):
        raise ValueError("expected at least two distinct integer taxa")
    cells = {key: set() for key in combinations(sorted(taxa), 3)}
    for a, b, c in triples:
        key = cell_key(a, b, c)
        if key not in cells:
            raise ValueError(f"invalid triple {key}")
        cells[key].add(c)
    if any(not value for value in cells.values()):
        raise ValueError("missing observation on a triple")
    return cells


def closure(cells, a, b, taxa):
    included = {a, b}
    while True:
        forced = {z for x, y in combinations(included, 2) for z in taxa - included
                  if cells[cell_key(x, y, z)] != {z}}
        if not forced:
            return frozenset(included)
        included.update(forced)


def representative(cells, block, taxa):
    # On (x,u,v) the outgroup x is represented by the candidate r.
    pairs = list(combinations(sorted(taxa - block), 2))
    for r in sorted(block):
        if all(all((r if z == x else z) in cells[cell_key(r, u, v)]
                   for z in cells[cell_key(x, u, v)])
               for x in block for u, v in pairs):
            return r
    return None


def decompose(cells, taxa):
    taxa = frozenset(taxa)
    subsets = {frozenset([x]) for x in taxa} | {taxa}
    subsets.update(closure(cells, a, b, taxa) for a, b in combinations(sorted(taxa), 2))
    reps = {}
    for block in subsets:
        rep = representative(cells, block, taxa)
        if rep is not None:
            reps[block] = rep
    children = {block: [] for block in reps}
    for block in reps:
        if block != taxa:
            parent = min((other for other in reps if block < other), key=len)
            children[parent].append(block)
    factors = []
    for block in sorted(reps, key=lambda b: (len(b), sorted(b))):
        if len(block) == 1:
            continue
        parts = sorted(children[block], key=min)
        labels = [reps[c] for c in parts]
        triples = []
        for key in combinations(sorted(labels), 3):
            for z in sorted(cells[key]):
                x, y = [t for t in key if t != z]
                triples.append([x, y, z])
        factors.append(dict(block=sorted(block), parts=[sorted(c) for c in parts],
                            labels=labels, triplets=triples))
    return factors


def construct_small(factors):
    """Construct an optimal binary network whenever every quotient has arity <= 3."""
    if any(len(f['parts']) > 3 for f in factors):
        return None
    children = {}
    roots = {}
    label_of = {}
    def node(*kids):
        v = len(children)
        children[v] = list(kids)
        return v
    for x in factors[-1]['block']:
        v = node()
        label_of[v] = x
        roots[(x,)] = v
    level = 0
    for f in factors:
        leaf = {i: roots[tuple(p)] for i, p in zip(f['labels'], f['parts'])}
        if len(leaf) == 2:
            top = node(*leaf.values())
        elif len(f['triplets']) == 1:
            x, y, z = f['triplets'][0]
            top = node(node(leaf[x], leaf[y]), leaf[z])
        else:
            nres = len(f['triplets'])
            level = max(level, nres - 1)
            x = next(iter(set(leaf) - {t[2] for t in f['triplets'][:2]}))
            b, c = sorted(set(leaf) - {x})
            h = node(leaf[x])
            left, right = leaf[b], leaf[c]
            if nres == 3:
                extra = node(right)
                left, right = node(left, extra), extra
            top = node(node(left, h), node(right, h))
        roots[tuple(f['block'])] = top
    return dict(root=top, leaves=label_of, arcs=[[u, v] for u, vs in children.items() for v in vs],
                level=level)


def analyze(taxa, triples):
    cells = read_table(taxa, triples)
    factors = decompose(cells, taxa)
    return dict(width=max(len(f['parts']) for f in factors), factors=factors,
                optimal_network=construct_small(factors))


if __name__ == '__main__':
    data = json.load(sys.stdin)
    json.dump(analyze(data['taxa'], data['triplets']), sys.stdout, indent=2)
    print()
