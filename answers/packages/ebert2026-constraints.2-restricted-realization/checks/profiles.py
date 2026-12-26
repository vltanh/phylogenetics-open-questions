"""Compare the complete LCA profile against direct reachability and family search."""

from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import networks
from networks_check import ancestry, check_class, evaluate
from normal_profile import normalize


def signatures(pairs, tables, le):
    profiles = set()
    for joins in tables:
        profiles.add(tuple(x is None for x in joins) + tuple(
            x is not None and y is not None and le(x, y) for x, y in product(joins, repeat=2)))
    return profiles


def graph_signature(pairs, below):
    table = evaluate(below, pairs)
    return signatures(pairs, [[table[p] for p in pairs]], lambda x, y: x in below[y])


def lift():
    rng = random.Random(1980)
    for n in range(1, 7):
        pairs = list(combinations_with_replacement(range(n), 2))
        end = n + n*(n-1)
        for _ in range(40):
            graph = {i: [] for i in range(end)}
            for v in range(-1, -10, -1):
                graph[v] = rng.sample(list(graph), rng.randint(1, min(len(graph), 6)))
            graph[-10] = list(graph)
            new = normalize(graph, pairs)
            assert graph_signature(pairs, ancestry(graph)) == graph_signature(
                pairs, check_class(new, end, "normal"))
    # Incomparable parents remain incomparable even with identical descendant leaves.
    dag = {-3: [-1, -2], -2: [0, 1], -1: [0, 1], 0: [], 1: []}
    for spare in range(3):
        try:
            result = normalize(dag, [(0, 1)])
        except ValueError as error:
            assert "spare" in str(error) and spare < 2
        else:
            assert spare == 2
            assert evaluate(check_class(result, 4, "normal"), [(0, 1)])[(0, 1)] is None
        dag[2+spare] = []
        dag[-3].append(2+spare)
    assert not any(networks.join(f, (0, 1)) is None for f in networks.families(3, "normal"))


def search():
    n = 4
    singles = [(x, x) for x in range(n)]
    doubles = list(combinations(range(n), 2))
    for kind in networks.CLASSES:
        full = list(networks.families(n, kind))
        for k in range(len(doubles)+1):
            for support in combinations(doubles, k):
                labels = {x for p in support for x in p}
                for include in (False, True):
                    pairs = support + tuple(p for p in singles if include or p[0] in labels)

                    def read(families):
                        tables = ([networks.join(f, p) for p in pairs] for f in families)
                        return signatures(pairs, tables, lambda x, y: x & y == x)

                    reduced = list(networks.profile_families(n, kind, pairs))
                    assert all(networks.valid(f, kind) for f in reduced)
                    assert read(reduced) == read(full), (kind, pairs)
    # The pair of interest uses labels at opposite ends of a large label set.
    p = (0, 99)
    assert networks.realize(100, [], [(p, p)], "normal", forbidden_mode="weak") is not None
    assert networks.realize(100, [], [(p, p)], "level1", forbidden_mode="weak") is None
    assert networks.forced(100, [], [(p, p)], "normal", p, p,
                           conditional=True, forbidden_mode="weak")
    assert not networks.forced(100, [], [(p, p)], "normal", p, p, forbidden_mode="weak")


if __name__ == "__main__":
    lift()
    search()
    print("PASS: normal witness transfer, ambiguous LCAs and every four-leaf pair support")
