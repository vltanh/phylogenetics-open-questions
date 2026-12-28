"""Check ranks on explicitly enumerated paths and compare edge charges."""
from fractions import Fraction
import json
import random
import sys

from verify import ROOT, all_dags, literal_distance, literal_paths, literal_vectors

sys.path.insert(0, str(ROOT))
from algorithm import DAG, estimate, modular_estimate, parse_network
from distances import moment_ranks, mu_exact, trip_distances, trip_ranks


def parts(net):
    paths = literal_paths(net, len(net.names) - 1)
    rows = []
    for v in range(len(net.names)):
        row = []
        for taxon in sorted(net.target_set):
            occurrences = [v in route for route, x in paths if x == taxon]
            assert occurrences
            row.append(0 if all(occurrences) else 1 if any(occurrences) else 2)
        rows.append(tuple(row))
    return rows


def literal_trip(a, b, x, y, root):
    def cost(net, keys, other):
        eligible = set(other if root else other[:-1])
        return Fraction(sum(keys[c] not in eligible for edges in net.children for c in edges),
                        net.edge_count)

    return (cost(a, x, y) + cost(b, y, x)) / 2


def same_classes(ranks, rows):
    assert len(ranks) == len(rows)
    assert len(set(ranks)) == len(set(rows)) == len(set(zip(ranks, rows)))


def test(a, b):
    tax = sorted(a.target_set)
    x = literal_vectors(a, tax)
    y = literal_vectors(b, tax)
    same_classes(moment_ranks(a, b), x + y)
    assert mu_exact(a, b) == literal_distance(x, y)
    x, y = parts(a), parts(b)
    for w in (1, 2, 64):
        same_classes(trip_ranks(a, b, w)[0], x + y)
        if a.edge_count and b.edge_count:
            d = trip_distances(a, b, w)
            assert d["edge_heads"] == literal_trip(a, b, x, y, False)
            assert d["all_vertices"] == literal_trip(a, b, x, y, True)


def main():
    example = json.loads((ROOT / "example.json").read_text())
    a, b = [parse_network(example[k]) for k in ("first", "second")]
    test(a, b)
    assert mu_exact(a, b) == 4
    assert trip_distances(a, b)["edge_heads"] == Fraction(15, 56)
    rng = random.Random(1731)
    for _ in range(6):
        for result in (estimate(a, b, bits=2, randbits=rng.getrandbits),
                       modular_estimate(a, b, randbelow=rng.randrange)):
            assert result["distance_lower_bound"] <= mu_exact(a, b)
    stem = DAG(("a", "b", "p", "r"), ((), (), (0, 1), (2,)), ("A", "B", None, None))
    bare = DAG(("a", "b", "r"), ((), (), (0, 1)), ("A", "B", None))
    assert trip_distances(stem, bare) == {"edge_heads": Fraction(1, 6), "all_vertices": 0}
    last = {}
    for n in range(1, 6):
        for dag in all_dags(n):
            if set().union(*dag.children) != set(range(n - 1)):
                continue
            tax = frozenset(dag.target_set)
            test(dag, last.get(tax, dag))
            last[tax] = dag
    for k in range(1, 18):
        # Permute a caterpillar against a star, including labels crossing block boundaries.
        marks = tuple(str(i) for i in range(k + 1))
        nodes = tuple(map(str, range(2 * k + 1)))
        arcs = ((),) * (k + 1) + ((0, 1),) + tuple((k + i, i + 1) for i in range(1, k))
        test(DAG(nodes, arcs, marks + (None,) * k),
             DAG(nodes[:k + 2], ((),) * (k + 1) + (tuple(range(k + 1)),),
                 marks[::-1] + (None,)))
    for fun in (mu_exact, trip_distances):
        try:
            fun(stem, a)
        except ValueError:
            pass
        else:
            raise AssertionError("different taxon sets")
    print("Exact rank classes and edge charges agree with path enumeration.")


if __name__ == "__main__":
    main()
