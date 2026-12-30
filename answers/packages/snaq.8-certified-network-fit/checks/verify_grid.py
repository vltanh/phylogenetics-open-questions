"""Independent checks for complete topology families and simultaneous fits."""

from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path

from genes import Arc, Network, Node, binary_networks, topology
from network_fit import evaluate, likelihood, tree_envelope, universal
from network_grid import compile_rows, fit_network, fit_point, rootings, tree_major


ROOT = Path(__file__).resolve().parents[1]


def fixture(name):
    return json.loads((ROOT / "examples" / f"{name}.json").read_text())


def main():
    # A rooted quartet is balanced or specified by a cherry and the outer leaf.
    expected = {topology(((0, a), tuple(i for i in range(1, 4) if i != a)), 4)
                for a in range(1, 4)}
    for a, b in combinations(range(4), 2):
        for c in set(range(4)) - {a, b}:
            expected.add(topology((((a,b),c),6-a-b-c),4))
    groups = [{topology(t, 4) for t in rootings(j)} for j in range(3)]
    assert set.union(*groups) == expected and sum(map(len, groups)) == len(expected)

    tips = tuple(range(4))
    rows = [(tips, (3, 2, 1), Q(1))]
    q = fixture("hybrid_cap")
    assert Q(evaluate(q)["upper"]) == Q(256, 945)
    for net in binary_networks(4, 0):
        tape, out = compile_rows(net, rows)
        major = tree_major(net, tips)
        y = {i: Q(1, 2) for i in tape.names}
        p = tape.forward(y)
        assert p[out[0][major]] > Q(1, 3)
        assert len(set(p[i] for j, i in enumerate(out[0]) if j != major)) == 1

    # Leaves 0,1 join at 4 and leaves 2,3 at 5. Their branches into 6
    # have transformed lengths x and y. The discordant probabilities are xy/3.
    net = Network(tuple(Node(Arc(4+i//2,1)) for i in tips) +
                  (Node(Arc(6,"x")), Node(Arc(6,"y"))))
    tape, out = compile_rows(net, rows)
    for k in (0,1,4):
        coords = [Q(i+1,k+2) for i in range(k+1)]
        def score(x, y):
            a = x*y/3
            return universal(rows[0][1])/likelihood(rows[0][1], (1-2*a,a,a))
        u = fit_network(net, rows, k)
        assert u == min(score(x,y) for x,y in product(coords, repeat=2))
        for x,y in product((Q(1,21), Q(11,12), Q(1)), repeat=2):
            assert fit_point(tape,out,rows,{"x":x,"y":y}) == score(x,y)
            assert Q(k+1,k+2)**360 * u <= score(x,y)

    # Each row uses disjoint loci. Enumerate unrooted trees independently by
    # choosing the middle leaf and pairing the rest into the endpoint cherries.
    data = fixture("shared_tree")
    matches = []
    for mid in range(5):
        left, *others = sorted(set(range(5))-{mid})
        for right in others:
            a = {left,right}
            b = set(others)-{right}
            hit = 0
            for row in data["rows"]:
                s = row["tips"]
                cherry = a if a <= set(s) else b
                j = next(j for j in range(3) if (s[0] in cherry) == (s[j+1] in cherry))
                hit += row["counts"][j] == 8
                counts = row["counts"]
                assert universal(counts)/tree_envelope(counts)[0] == Q(1,45)
            matches.append(hit)
    assert max(matches) == 2
    result = evaluate(data)
    assert Q(result["lower"]) == Q(3937,45) and result["reject"]
    assert Q(result["upper"]) >= Q(result["lower"])
    print("Quartet roots, joint fits, hybrid candidates and tree incompatibility passed.")


if __name__ == "__main__":
    main()
