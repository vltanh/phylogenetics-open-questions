"""Independent graph and clause enumeration for the network characterizations."""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import random

from verify import labels, predicates, relation_returns
from networks import Diagram, incidence, network, problem, profiles
from solve import solve


def direct(g):
    """Recover least vertices directly by intersecting ancestral sets."""
    vertices = range(g.size)
    below = [{u} for u in vertices]
    for u, v in g.arcs:
        below[u].add(v)
    for w in vertices:
        for u in vertices:
            if w in below[u]:
                below[u].update(below[w])
    assert all(u not in below[v] for u, v in g.arcs)
    anc = [{v for v in vertices if x in below[v]} for x in g.leaf]
    loc = {}
    for a, b in labels(len(g.leaf)):
        common = anc[a] & anc[b]
        if common:
            least = set.intersection(*(below[v] for v in common)) & common
            assert len(least) <= 1
            if least:
                loc[a, b] = next(iter(least))
    order = frozenset((p, q) for p, q in product(loc, repeat=2) if loc[p] in below[loc[q]])
    return loc, order, below


def check_witness(g, n, degree, binary, data):
    vertices = range(g.size)
    assert len(set(g.leaf)) == len(g.leaf) == n
    assert len(g.arcs) == len(set(g.arcs))
    assert g.size <= ((2 << n) - 2*n - 1 if binary else (1 << n) - 1)
    if binary and len(problem(n, *data).support) == n*(n+1)//2:
        assert g.size <= n*(n-1)+1
    indegree = Counter(v for u, v in g.arcs)
    outdegree = Counter(u for u, v in g.arcs)
    assert set(vertices) - set(outdegree) == set(g.leaf)
    assert max(outdegree.values(), default=0) <= degree
    loc, order, below = direct(g)
    roots = [u for u in vertices if not indegree[u]]
    assert len(roots) == 1 and len(below[roots[0]]) == g.size
    if binary:
        types = {(0, 2), (1, 0), (1, 2), (2, 1)} if n > 1 else {(0, 0)}
        assert all((indegree[u], outdegree[u]) in types for u in vertices)
    else:
        assert 1 not in outdegree.values()
    assert all(p in loc and q in loc for part in data for p, q in part)
    assert predicates(order, relation_returns(data[0], labels(n)), *data)


def all_small_networks(n):
    """Leaves have the first indices. Every other vertex points strictly down."""
    families = {2: set(), 3: set()}
    for size in range(n, 1 << n):
        options = [[tuple((u, v) for v in subset)
                    for k in (2, 3) for subset in combinations(range(u), k)]
                   for u in range(n, size)]
        for blocks in product(*options):
            arcs = sum(blocks, ())
            if len({v for _, v in arcs}) != size - 1:
                continue
            loc, order, _ = direct(Diagram(size, arcs, tuple(range(n))))
            for degree, signatures in families.items():
                if all(len(block) <= degree for block in blocks):
                    signatures.add((frozenset(loc), order))
    return families


def subsets(s):
    return [a for k in range(len(s)+1) for a in combinations(s, k)]


def exhaustive(counts):
    rng = random.Random(1966)
    for n in (1, 2, 3):
        symbols = labels(n)
        pairs = tuple(combinations(range(n), 2))
        family = all_small_networks(n)
        arcs = list(product(symbols, repeat=2))
        proper = list(product(pairs, repeat=2))
        unoriented = subsets(tuple(combinations(pairs, 2)))
        samples = [tuple(tuple(rng.sample(arcs, rng.randrange(min(k, len(arcs))+1)))
                         for k in (5, 3, 2)) for _ in range(300)]
        samples += list(product(subsets(proper), unoriented, unoriented))
        for data in samples:
            support = {p for part in data for edge in part for p in edge}
            raw = relation_returns(data[0], symbols)
            i = problem(n, *data)
            for degree, signatures in family.items():
                expected = any(support <= known and predicates(order, raw, *data)
                               for known, order in signatures)
                for binary in ((False, True) if degree == 2 else (False,)):
                    g = network(i, degree, binary)
                    assert (g is not None) == expected, (n, degree, binary, data)
                    counts["feasibility_vs_enumerated_dags"] += 1
                    if g is not None:
                        check_witness(g, n, degree, binary, data)
                        counts["networks_checked_by_ancestry"] += 1


def supplied_dags(counts):
    rng = random.Random(17003)
    for n in range(1, 7):
        symbols = labels(n)
        arcs = list(product(symbols, repeat=2))
        for _ in range(200):
            size = rng.randint(n, n+8)
            edges = tuple((u, v) for u in range(n, size)
                          for v in rng.sample(range(u), rng.randint(1, u)))
            g = Diagram(size, edges, tuple(range(n)))
            loc, order, below = direct(g)
            for data in [((), (), ()), (tuple((p, p) for p in symbols), (), ()),
                         tuple(tuple(rng.sample(arcs, rng.randint(0, min(k, len(arcs)))))
                               for k in (5, 3, 2))]:
                supported = all(p in loc and q in loc for part in data for p, q in part)
                expected = supported and predicates(order, relation_returns(data[0], symbols), *data)
                got = incidence(problem(n, *data), g)
                assert (got is not None) == expected
                if got:
                    marked, clusters = got
                    for (a, b), v in loc.items():
                        key = 1 << a | 1 << b
                        if key in marked:
                            assert marked[key] == v
                    assert clusters == [sum(1 << x for x in range(n) if x in descendants)
                                        for descendants in below]
                counts["incidence_vs_ancestry"] += 1


def profile_checks(counts):
    """Enumerate set assignments independently, including cases beyond the DAG search."""
    rng = random.Random(1142)
    n = 4
    symbols = labels(n)
    proper = tuple(combinations(range(n), 2))
    options = [[sum(1 << x for x in set(p) | set(extra))
                for extra in subsets(sorted(set(range(n)) - set(p)))] for p in proper]
    profiles_by_order = []
    for choice in product(*options):
        mu = {**dict(zip(proper, choice)), **{(x, x): 1 << x for x in range(n)}}
        if any(((1 << a | 1 << b) & s) == (1 << a | 1 << b) and (mu[a, b] | s) != s
               for a, b in proper for s in choice):
            continue
        order = {(p, q) for p, q in product(symbols, repeat=2) if mu[p] | mu[q] == mu[q]}
        profiles_by_order.append((choice, order))
    full = tuple((p, p) for p in proper)
    arcs = list(product(symbols, repeat=2))
    for _ in range(120):
        r = full + tuple(rng.sample(arcs, rng.randrange(4)))
        data = (r, rng.sample(arcs, rng.randrange(3)), rng.sample(arcs, rng.randrange(3)))
        raw = relation_returns(r, symbols)
        expected = {w for w, order in profiles_by_order if predicates(order, raw, *data)}
        got = [tuple(mu[1 << x | 1 << y] for x, y in proper) for mu in profiles(problem(n, *data))]
        assert set(got) == expected and len(got) == len(expected)
        counts["profiles_vs_set_assignments"] += 1


def delay_examples(counts):
    data = ((((0, 1), (0, 2)), ((1, 2), (0, 2))), (), ())
    for e, m in product(range(7), repeat=2):
        n = e + 4
        root = n + 2 + m
        arcs = [(root, v) for v in range(root)]
        arcs += [(n, 0), (n, 1), (n+1, 1), (n+1, 2)]
        arcs += [(u, v) for u in range(n+2, root) for v in (0, 3)]
        g = Diagram(root + 1, tuple(arcs), tuple(range(n)))
        loc, _, _ = direct(g)
        assert (loc[0, 1], loc[1, 2], loc[0, 2]) == (n, n+1, root)
        assert incidence(problem(n, *data), g)
        assert all(k >= 2 for k in Counter(u for u, _ in arcs).values())
        counts["delay_witnesses"] += 1


def regressions():
    def read(stem):
        return json.loads((Path(__file__).resolve().parents[1] / "examples" / (stem + ".json")).read_text())

    family = read("family")
    fan = read("fan")
    fork = read("raw-fork")
    assert solve(fan)["height"] == 1
    assert not solve(fan, binary=True)["realizable"]
    assert solve(fan, degree=3)["realizable"]
    assert not solve(fork)["realizable"]
    assert solve(fork, binary=True)["realizable"]
    assert solve(fan, family=family)["family_index"] == 0
    assert solve(fork, family=family)["family_index"] == 1
    assert not solve(fork, family=[])["realizable"]
    assert solve({"leaves": ["a"]}, degree=0)["realizable"]
    assert not solve({"leaves": ["a", "b"]}, degree=1)["realizable"]
    # Every pair must have an LCA, without any information on their relative order.
    listed = {"leaves": ["a", "b", "c"],
              "R": [[list(p), list(p)] for p in combinations("abc", 2)]}
    assert solve(listed, binary=True)["realizable"]
    for n in range(4, 8):
        data = ((), tuple(combinations([(0, x) for x in range(1, n)], 2)), ())
        g = network(problem(n, *data), 2, True)
        check_witness(g, n, 2, True, data)
        indegree = Counter(v for u, v in g.arcs)
        assert any(indegree[u] == indegree[v] == 2 for u, v in g.arcs)
    invalid = [
        {"size": 4, "arcs": [[3, 3]], "leaf_vertices": {"a": 0, "b": 1, "c": 2}},
        {"size": 4, "arcs": [[3, 5]], "leaf_vertices": {"a": 0, "b": 1, "c": 2}},
        {"size": 4, "arcs": [], "leaf_vertices": {"a": 0, "b": 1, "c": 2}},
    ]
    for bad in invalid:
        try:
            solve(fork, family=[bad])
        except ValueError:
            continue
        raise AssertionError("accepted an invalid graph")


if __name__ == "__main__":
    counts = Counter()
    regressions()
    supplied_dags(counts)
    delay_examples(counts)
    profile_checks(counts)
    exhaustive(counts)
    print(json.dumps(dict(counts), indent=2, sort_keys=True))
