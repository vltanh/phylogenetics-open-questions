"""Compare partition search with brute force over all ordered DAGs on three taxa."""
import itertools
import random
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'algorithm'))
from realization import minimum, coloring_relation


def independent_signatures(n, largest):
    pairs = list(itertools.combinations_with_replacement(range(n), 2))
    cheapest = {}
    for inner in range(largest + 1):
        N = n + inner
        # The internal vertices are listed in child-before-parent order.
        options = [range(1, 1 << u) for u in range(n, N)]
        for child_masks in itertools.product(*options):
            down = [1 << u for u in range(N)]
            child_union = 0
            for u, mask in enumerate(child_masks, n):
                child_union |= mask
                for j in range(u):
                    if mask & (1 << j):
                        down[u] |= down[j]
            rooted = (N - child_union.bit_count() == 1)
            lcas = []
            for a, b in pairs:
                common = [i for i in range(N)
                          if (down[i] >> a) & (down[i] >> b) & 1]
                # A unique minimal vertex of a finite order is least.
                lcas.append(next((i for i in common
                                  if all(down[j] >> i & 1 for j in common)), None))
            strict = same = 0
            for i, u in enumerate(lcas):
                for j, v in enumerate(lcas):
                    if u is None or v is None:
                        continue
                    flag = 1 << (i * len(pairs) + j)
                    if u == v:
                        same |= flag
                    elif down[v] >> u & 1:
                        strict |= flag
            old = cheapest.setdefault((strict, same), [N, None])
            if rooted and old[1] is None:
                old[1] = N
    return pairs, cheapest


def required_bits(pairs, relation):
    successors = {p: set() for p in pairs}
    for p, q in relation:
        successors[p].add(q)
    for q in pairs:
        for p in pairs:
            if q in successors[p]:
                successors[p].update(successors[q])
    strict = same = 0
    for p, q in relation:
        flag = 1 << (pairs.index(p)*len(pairs) + pairs.index(q))
        if p in successors[q]:
            same |= flag
        else:
            strict |= flag
    return strict, same


def verify_witness(n, relation, network, witness):
    size, arcs = witness
    desc = [{u} for u in range(size)]
    parents = set()
    children = set()
    for above, below in arcs:
        desc[above].add(below)
        parents.add(above)
        children.add(below)
    for via in range(size):
        for u in range(size):
            if via in desc[u]:
                desc[u].update(desc[via])
    assert set(range(size)) - parents == set(range(n))
    assert all(u == v or u not in desc[v] for u in range(size) for v in desc[u])
    if network:
        assert size - len(children) == 1
    pairs = list(itertools.combinations_with_replacement(range(n), 2))
    strict, same = required_bits(pairs, relation)
    lca = {}
    for p in {p for edge in relation for p in edge}:
        common = [u for u in range(size) if set(p) <= desc[u]]
        least, = [u for u in common if all(u in desc[v] for v in common)]
        lca[p] = least
    for p, q in relation:
        flag = 1 << (pairs.index(p)*len(pairs) + pairs.index(q))
        if same & flag:
            assert lca[p] == lca[q]
        else:
            assert strict & flag and lca[p] != lca[q] and lca[p] in desc[lca[q]]


def compare():
    pairs, signatures = independent_signatures(3, 4)
    big = [p for p in pairs if p[0] != p[1]]
    arcs = list(itertools.product(big, repeat=2))
    relations = [{edge for i, edge in enumerate(arcs) if mask >> i & 1}
                 for mask in range(1 << len(arcs))]
    rng = random.Random(499)
    all_arcs = list(itertools.product(pairs, repeat=2))
    relations.extend(set(rng.sample(all_arcs, rng.randrange(1, 15))) for _ in range(500))
    for relation in relations:
        strict, same = required_bits(pairs, relation)
        for network in [False, True]:
            lower = min((v[network] for (s, e), v in signatures.items()
                         if strict & ~s == same & ~e == 0 and v[network] is not None),
                        default=None)
            witness = minimum(3, relation, network)
            if witness is not None:
                verify_witness(3, relation, network, witness)
            assert (witness[0] if witness is not None else None) == lower, (relation, network)
    print(f"{len(relations)} relations checked in both conventions against all DAGs on three leaves and up to four internal vertices")


def coloring():
    examples = [(2, [(0, 1)], 2), (3, [(0, 1), (1, 2)], 2),
                (3, [(0, 1), (1, 2), (2, 0)], 3),
                (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2),
                (4, [(0, 1), (2, 3)], 2),
                (4, list(itertools.combinations(range(4), 2)), 4)]
    for n, edges, chromatic in examples:
        for rooted in [False, True]:
            relation = coloring_relation(n, edges)
            witness = minimum(2*n, relation, rooted)
            assert witness[0] == 2*n + chromatic + 1
            verify_witness(2*n, relation, rooted, witness)
    assert minimum(1, [], True) == (1, [])
    assert minimum(4, [], False) == (4, [])
    assert minimum(4, [], True)[0] == 5
    print("six chromatic optima checked in both conventions and three empty-relation boundary cases")


if __name__ == '__main__':
    compare()
    coloring()
