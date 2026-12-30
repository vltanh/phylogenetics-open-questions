"""Exhaust the switchings, close pairs and cap choices on small inputs."""
from fractions import Fraction
from itertools import combinations
from math import comb
from random import Random

from verify import all_triplets, direct_label_choice, normal, switch_signatures
from representative import fit, group_count, grouped, grouped_graph, relabel


def exact_cases(n):
    all_rows = set(all_triplets(n))
    pairs = tuple(combinations(range(n), 2))
    for u, v in pairs:
        net, _, _ = grouped_graph(n, (u, v), [1]*(n-2))
        assert normal(net, n)
        assert switch_signatures(net, n) == {t for t in all_rows if t[:2] != (u, v)}
    if n > 2:
        dense = fit(n, [(*t, 1) for t in all_rows])
        assert Fraction(dense["certified_weight"]) == len(all_rows) - n + 2
        assert Fraction(dense["guaranteed_ratio"]) == 1-Fraction(1, comb(n, 2))
    rng = Random(n)
    examples = [[], [(*row, "1/3") for row in sorted(all_rows)]]
    for _ in range(10):
        examples.append([(*t, str(Fraction(rng.randrange(10), rng.randrange(1, 8))))
                         for t in sorted(all_rows) if rng.randrange(3)])
    for rows in examples:
        rows = rows + [(b,a,c,w) for a,b,c,w in rows[:3]]
        result = fit(n, rows)
        assert result["optimal"] and normal(result["children"], n)
        total = sum(Fraction(w) for *_, w in rows)
        costs = {(u,v): sum(Fraction(w) for a,b,_,w in rows if {a,b} == {u,v}) for u,v in pairs}
        best = total - min(costs.values())
        assert Fraction(result["certified_weight"]) == best
        assert Fraction(result["omitted_weight"]) == total-best
        assert tuple(result["anchors"]) == min(costs, key=lambda p: (costs[p],p))
        for cap in range(n):
            out = fit(n, rows, cap)
            assert normal(out["children"], n) and out["reticulations"] <= cap
            seen = switch_signatures(out["children"], n)
            score = sum(Fraction(w) for a,b,c,w in rows if (min(a,b),max(a,b),c) in seen)
            assert best >= score >= Fraction(out["certified_weight"]) >= Fraction(out["guaranteed_ratio"])*total
            if out["optimal"]:
                assert score == best


def caps():
    for n in range(3, 11):
        for r in range(1, n-1):
            template = grouped(n, r)
            assert normal(template.arcs, n)
            actual = switch_signatures(template.arcs, n)
            assert actual == {t for t in all_triplets(n) if template.certified(*t)}
            assert len(actual) == template.bound
            assert (r-2)*3*comb(n,3) <= r*template.bound
            if n <= 6:
                w = {t: i % 5 for i,t in enumerate(all_triplets(n))}
                assert relabel(template, w) == direct_label_choice(template, w)
    for t in range(1, 80):
        for r in range(1,t+1):
            q, k = divmod(t,r)
            b = group_count(t+2, [q+1]*k + [q]*(r-k))
            assert (r-2)*3*comb(t+2,3) <= r*b


if __name__ == "__main__":
    for size in range(2, 9):
        exact_cases(size)
    caps()
    for bad in [True, -1, "1/0", 0.5]:
        try:
            fit(3, [(0,1,2,bad)])
        except (ValueError, ZeroDivisionError):
            continue
        raise AssertionError(bad)
    print("Exact scores, extremal inputs, switchings, capacity bounds and rational weights passed.")
