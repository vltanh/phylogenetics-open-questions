"""Independent exhaustive checks of placement losses, movement and matching."""
from collections import defaultdict
from itertools import combinations, permutations
from random import Random

from search import (all_labels, costs, loss_floor, matching_cost, minimum, parts, placement_map,
                    quartet_cost, rf_half)
from verify import binaries, leaves, restrict


def check_paths(tree):
    r = len(all_labels(tree))
    full = placement_map(tree, 99)
    # Adjacent edges meet at the parent of the smaller rooted cluster or are sisters.
    base = parts(tree)
    parent = {a: min((b for b in base if a < b), key=len) for a in base[:-1]}
    graph = defaultdict(set)
    for a, b in combinations(base, 2):
        if parent.get(a) == b or parent.get(b) == a or parent.get(a) == parent.get(b):
            graph[a].add(b)
            graph[b].add(a)
    for candidate, edge in full.items():
        dist = {edge: 0}
        queue = [edge]
        for a in queue:
            for b in graph[a]:
                if b not in dist:
                    queue.append(b)
                    dist[b] = dist[a]+1
        for other, target in full.items():
            d = dist[target]
            assert rf_half(candidate, other) == d
            assert quartet_cost(candidate, other) >= loss_floor(d, r) >= (r-2)*d


def independent_quartets(tree):
    adjacency = defaultdict(set)

    def build(u, parent):
        adjacency[u].add(parent)
        adjacency[parent].add(u)
        if not isinstance(u, int):
            build(u[0], u)
            build(u[1], u)

    build(tree, None)
    d = {}
    for leaf in all_labels(tree):
        d[leaf] = {leaf: 0}
        queue = [leaf]
        for u in queue:
            for v in adjacency[u]:
                if v not in d[leaf]:
                    d[leaf][v] = d[leaf][u]+1
                    queue.append(v)
    result = {}
    for a, b, c, z in combinations(all_labels(tree), 4):
        q = frozenset((a, b, c, z))
        pairs = [(d[a][b]+d[c][z], b), (d[a][c]+d[b][z], c), (d[a][z]+d[b][c], z)]
        (first, partner), (second, _), (third, _) = sorted(pairs, key=lambda x: x[0])
        assert first < second == third
        side = frozenset((a, partner))
        result[q] = frozenset((side, q-side))
    return result


def compare(ref, base, alternatives):
    observations = independent_quartets(ref)
    opt = {}
    for t in alternatives:
        table = costs(ref, t)
        brute = min(sum(row[i] for row, i in zip(table, p))
                    for p in permutations(range(len(table))))
        assert matching_cost(ref, t) == brute
        qd = sum(u != observations[q] for q, u in independent_quartets(t).items())
        assert quartet_cost(ref, t) == qd
        for name, value in [('matching', brute), ('quartet', qd)]:
            opt[name] = min(opt.get(name, value), value)
    for objective in opt:
        loss, winner, (lower, estimate, upper) = minimum(ref, base, objective)
        assert loss == opt[objective] and winner in alternatives
        assert lower <= loss <= estimate <= upper
        if objective == 'matching':
            assert upper <= (len(all_labels(ref))//2)*loss


def separation():
    """Every RF optimum is strictly worse in the indicated objective."""
    examples = [
        ('matching', ((((0, (2, 4)), 5), 1), 3), ((0, 1), (2, 3)), 3, 6, 5),
        ('quartet', ((0, (((1, 2), 3), 5)), (4, 6)), (0, (((1, 4), 2), 3)), 4, 40, 35),
    ]
    for objective, ref, base, f, constrained, optimum in examples:
        trees = [t for t in binaries(tuple(sorted(leaves(ref))))
                 if restrict(t, leaves(base)) == base]
        compare(ref, base, trees)
        score = matching_cost if objective == 'matching' else quartet_cost
        assert min(rf_half(ref, t) for t in trees) == f
        assert min(score(ref, t) for t in trees if rf_half(ref, t) == f) == constrained
        assert min(score(ref, t) for t in trees) == optimum


def main():
    separation()
    rng = Random(1555)
    for size in range(2, 6):
        for tree in binaries(tuple(range(size))):
            check_paths(tree)
    for size in range(3, 7):
        full = binaries(tuple(range(size)))
        for kept in range(2, size+1):
            retained = frozenset(range(kept))
            groups = defaultdict(list)
            for t in full:
                groups[restrict(t, retained)].append(t)
            inputs = [(ref, base) for ref in full for base in groups]
            if size >= 5:
                inputs = rng.sample(inputs, min(40, len(inputs)))
            for ref, base in inputs:
                compare(ref, base, groups[base])
    print('Placement geometry, assignment and independent quartet checks passed.')


if __name__ == '__main__':
    main()
