"""Nonadaptive full-quartet consistency tester with one fixed anchor."""
from dataclasses import dataclass
from itertools import combinations
from math import ceil, log
from random import Random


def canonical_split(a, b, c, d):
    return tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, d))))))


def clades(tree):
    visits = [(tree, False)]
    built = []
    while visits:
        node, children_done = visits.pop()
        if isinstance(node, int):
            cluster = frozenset({node})
        elif children_done:
            right, left = built.pop(), built.pop()
            cluster = left | right
        else:
            left, right = node
            visits.extend(((node, True), (right, False), (left, False)))
            continue
        built.append(cluster)
        yield cluster


def tree_tips(tree):
    pending = [tree]
    while pending:
        node = pending.pop()
        if isinstance(node, int):
            yield node
        else:
            pending.extend(reversed(node))


def quartet_from_clades(clusters, quartet):
    tips = frozenset(quartet)
    for cluster in clusters:
        side = cluster & tips
        if len(side) == 2:
            return canonical_split(*side, *(tips - side))
    raise ValueError("quartet cannot be restricted from the supplied tree")


def anchored_decode(taxa, anchor, table):
    """Return a tree rooted along the anchor edge, or None."""
    leaves = tuple(sorted(set(taxa) - {anchor}))
    triples = {}
    for triple in combinations(leaves, 3):
        split = table[tuple(sorted((*triple, anchor)))]
        pair, = (pair for pair in split if anchor not in pair)
        triples[triple] = pair

    pending = [set(leaves)]
    built = []
    while pending:
        group = pending.pop()
        if group is None:
            right, left = built.pop(), built.pop()
            built.append((left, right))
            continue
        if len(group) == 1:
            built.append(next(iter(group)))
            continue
        adjacency = {x: set() for x in group}
        for triple in combinations(sorted(group), 3):
            x, y = triples[triple]
            adjacency[x].add(y)
            adjacency[y].add(x)
        remaining = set(group)
        parts = []
        while remaining:
            first = min(remaining)
            visited = [first]
            remaining.remove(first)
            for node in visited:
                new = adjacency[node] & remaining
                visited.extend(sorted(new))
                remaining.difference_update(new)
            parts.append(set(visited))
        if len(parts) != 2:
            return None
        pending.extend((None, parts[1], parts[0]))

    rooted, = built
    candidate = (anchor, rooted)
    clusters = tuple(clades(candidate))
    for triple in triples:
        quartet = tuple(sorted((*triple, anchor)))
        if quartet_from_clades(clusters, quartet) != table[quartet]:
            return None
    return candidate


@dataclass(frozen=True)
class Round:
    base: frozenset[int]
    verification: tuple[tuple[int, ...], ...]

    def union(self):
        return self.base.union(*self.verification)

    def queries(self, anchor):
        sampled = sorted(self.union() - {anchor})
        anchored = {tuple(sorted((*triple, anchor))) for triple in combinations(sampled, 3)}
        return anchored.union(self.verification)


def check_round(anchor, round_, cache):
    tree = anchored_decode(round_.union(), anchor, cache)
    if tree is None:
        return False
    clusters = tuple(clades(tree))
    return all(quartet_from_clades(clusters, q) == cache[q] for q in round_.verification)


def test_consistency(taxa, oracle, epsilon, delta=1/3, anchor=None, seed=None):
    """Return (acceptance, number of queries) for a labelled complete input."""
    taxa = tuple(sorted(set(taxa)))
    if len(taxa) < 4 or not 0 < epsilon < 1 or not 0 < delta <= 1/3:
        raise ValueError("need at least four taxa and parameters in the theorem's ranges")
    if anchor is None:
        anchor = taxa[0]
    if anchor not in taxa:
        raise ValueError("anchor must be an input taxon")
    others = tuple(x for x in taxa if x != anchor)
    rand = Random(seed)
    m = ceil(log(6) / epsilon)
    s = min(len(taxa), 144 * m)
    repetitions = ceil(-log(delta) / log(3))
    rounds = [
        Round(frozenset((anchor, *rand.sample(others, s-1))),
              tuple(tuple(sorted(rand.sample(taxa, 4))) for _ in range(m)))
        for _ in range(repetitions)
    ]
    query_set = set().union(*(round_.queries(anchor) for round_ in rounds))
    cache = {q: oracle(q) for q in sorted(query_set)}
    return all(check_round(anchor, round_, cache) for round_ in rounds), len(cache)
