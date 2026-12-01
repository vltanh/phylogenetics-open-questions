"""Deterministic balanced-spine fitting for complete rooted triplet and quartet tables.

Taxa are distinct integers. A rooted table maps a sorted triple to its outgroup.
A quartet table maps a sorted four-set to the taxon paired with its smallest taxon.
The returned nested pairs encode a binary tree. Ignore its root for quartet scoring.
"""
from functools import cmp_to_key
from itertools import combinations, product
import json
import sys


def sign(x):
    return (x > 0) - (x < 0)


def relation(table, a, b):
    if a == b:
        return 0
    return table[a, b] if a < b else -table[b, a]


VALID_TRIANGLES = {
    (sign(x-y), sign(x-z), sign(y-z)) for x, y, z in product(range(3), repeat=3)
}


def fit_order(taxa, table):
    """Fit an ordered partition by the edge-disjoint triangle packing in the paper."""
    taxa = tuple(sorted(taxa))
    marked = set()
    for a, b, c in combinations(taxa, 3):
        edges = ((a, b), (a, c), (b, c))
        if not marked.isdisjoint(edges):
            continue
        if tuple(table[e] for e in edges) not in VALID_TRIANGLES:
            marked.update(edges)

    if not marked:
        ordered = sorted(taxa, key=cmp_to_key(lambda a, b: relation(table, a, b)))
        blocks = []
        for a in ordered:
            if not blocks or relation(table, blocks[-1][0], a) != 0:
                blocks.append([])
            blocks[-1].append(a)
        return tuple(tuple(block) for block in blocks)

    def fit(subset):
        if len(subset) <= 1:
            return (subset,) if subset else ()
        for pivot in subset:
            side = {a: relation(table, a, pivot) for a in subset}
            errors = removed = 0
            for a, b in combinations(subset, 2):
                if side[a] == side[b] != 0:
                    continue
                errors += table[a, b] != sign(side[a]-side[b])
                removed += (a, b) in marked
            if errors <= 3*removed:
                left, middle, right = (tuple(a for a in subset if side[a] == s)
                                       for s in (-1, 0, 1))
                return fit(left) + (middle,) + fit(right)
        raise AssertionError("the triangle charging inequality requires a pivot")
    return fit(taxa)


def spine_outgroup(triple, level):
    """None denotes three leaves of one block, whose resolution is deferred."""
    a, b, c = triple
    i, j, k = level[a], level[b], level[c]
    if i == j:
        return None if i == k else c
    if i == k:
        return b
    if j == k:
        return a
    return max(triple, key=level.__getitem__)


def ladder(taxa):
    tree = taxa[0]
    for a in taxa[1:]:
        tree = (tree, a)
    return tree


def solve_rooted(taxa, table):
    """Return a rooted binary tree for a complete singly resolved input table."""
    def solve(subset):
        if len(subset) < 3:
            return ladder(subset)
        best = None
        for pivot in subset:
            others = tuple(a for a in subset if a != pivot)
            comparisons = {}
            for a, b in combinations(others, 2):
                out = table[tuple(sorted((pivot, a, b)))]
                comparisons[a, b] = 0 if out == pivot else (1 if out == a else -1)
            blocks = fit_order(others, comparisons)
            if any(8*len(block) > 7*len(subset) for block in blocks):
                continue
            level = {a: i for i, block in enumerate(blocks) for a in block}
            level[pivot] = -1
            cost = 0
            for triple in combinations(subset, 3):
                out = spine_outgroup(triple, level)
                cost += out is not None and out != table[triple]
            if best is None or cost < best[0]:
                best = (cost, pivot, blocks)
        if best is None:
            return ladder(subset)
        _, tree, blocks = best
        for block in blocks:
            tree = (tree, solve(block))
        return tree
    return solve(tuple(sorted(taxa)))


def quartet_mate(quad, partner, anchor):
    first = quad[0]
    if anchor == first:
        return partner
    if anchor == partner:
        return first
    return next(x for x in quad if x not in (first, partner, anchor))


def distances(tree):
    """Unit edge distances on the returned tree, including its chosen root."""
    result = {}
    def visit(vertex):
        if isinstance(vertex, int):
            return {vertex: 0}
        left, right = map(visit, vertex)
        for a, da in left.items():
            for b, db in right.items():
                result[min(a, b), max(a, b)] = da+db+2
        return {a: dist+1 for subtree in (left, right) for a, dist in subtree.items()}
    visit(tree)
    return result


def quartet_table(taxa, tree):
    dist = distances(tree)
    result = {}
    for q in combinations(sorted(taxa), 4):
        a, b, c, d = q
        sums = ((dist[a,b]+dist[c,d], b), (dist[a,c]+dist[b,d], c),
                (dist[a,d]+dist[b,c], d))
        result[q] = min(sums)[1]
    return result


def solve_quartets(taxa, table):
    """Run all outgroups and choose the tree of least observed quartet cost."""
    taxa = tuple(sorted(taxa))
    if not taxa or len(set(taxa)) != len(taxa):
        raise ValueError("expected nonempty, distinct taxon labels")
    if set(table) != set(combinations(taxa, 4)) or any(b not in q[1:] for q, b in table.items()):
        raise ValueError("expected one valid split per four-set")
    if len(taxa) < 4:
        return 0, ladder(taxa)
    best = None
    for pivot in taxa:
        others = tuple(a for a in taxa if a != pivot)
        rooted = {}
        for triple in combinations(others, 3):
            q = tuple(sorted((*triple, pivot)))
            rooted[triple] = quartet_mate(q, table[q], pivot)
        tree = (pivot, solve_rooted(others, rooted))
        predicted = quartet_table(taxa, tree)
        cost = sum(predicted[q] != observed for q, observed in table.items())
        if best is None or cost < best[0]:
            best = (cost, tree)
    return best


if __name__ == "__main__":
    # JSON file with integer taxa and rows [a,b,c,d] denoting ab|cd.
    with open(sys.argv[1], encoding="utf-8") as stream:
        instance = json.load(stream)
    observed = {}
    for a, b, c, d in instance["quartets"]:
        q = tuple(sorted((a, b, c, d)))
        if len(set(q)) != 4 or q in observed:
            raise ValueError("invalid or duplicate quartet")
        observed[q] = {a: b, b: a, c: d, d: c}[q[0]]
    cost, tree = solve_quartets(instance["taxa"], observed)
    print(json.dumps({"cost": cost, "tree": tree}))
