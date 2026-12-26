#!/usr/bin/env python3
"""Independent rational enumeration and actual ranked-graph quotient checks."""
import json
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from prior import (enumerate_histories, count_law, graph_from_history,
                   history_from_graph, unmarked_key, marking_multiplicity,
                   donor_parents, log_density)

@lru_cache(None)
def stirling(n, h):
    if n == h == 0: return 1
    if n == 0 or h == 0: return 0
    return (n - 1) * stirling(n - 1, h) + stirling(n - 1, h - 1)


def direct_count_mass(d, t, a, theta):
    @lru_cache(None)
    def visit(dd, tt):
        if (dd, tt) == (1, 0): return (F(1),)
        q = a * comb(dd, 2) + 2 * comb(tt, 2) + theta * tt
        out = [F(0)] * (tt + 1)
        if dd >= 2:
            for h, x in enumerate(visit(dd - 1, tt)): out[h] += a * comb(dd, 2) / q * x
        if tt >= 2:
            for h, x in enumerate(visit(dd, tt - 1)): out[h] += 2 * comb(tt, 2) / q * x
        if tt:
            for h, x in enumerate(visit(dd + 2, tt - 1)): out[h + 1] += theta * tt / q * x
        return tuple(out)
    return visit(d, t)


def main():
    a, theta = F(3, 2), F(2, 3)
    total = groups = 0
    graph_cases = []
    for d, t in [(1, 0), (2, 0), (3, 0), (1, 1), (2, 1), (3, 1), (1, 2), (2, 2)]:
        rows = list(enumerate_histories(d, t, a, theta))
        assert len({h for h, _ in rows}) == len(rows)
        assert sum(w for _, w in rows) == 1
        law = [F(0)] * (t + 1)
        quotient = defaultdict(list)
        for history, weight in rows:
            h = sum(kind == 'H' for kind, _ in history)
            nd = sum(kind == 'D' for kind, _ in history)
            nt = sum(kind == 'T' for kind, _ in history)
            assert nd + 1 == d + 2 * h and nt + h == t
            assert len(history) + 1 == d + t + 2 * h <= d + 3 * t
            law[h] += weight
            graph = graph_from_history(d, t, history)
            assert history_from_graph(d, t, graph) == history
            quotient[unmarked_key(graph)].append((history, weight, graph))
            assert all(parent > rank for rank, pair in donor_parents(graph).items() for parent in pair)
        assert law == count_law(t, theta)
        for key, variants in quotient.items():
            history, w, graph = variants[0]
            assert len(variants) == marking_multiplicity(graph)
            assert all(v[1] == w for v in variants)
            assert sum(v[1] for v in variants) == len(variants) * w
        target = [F(0)] + [F(1, t)] * t if t else [F(1)]
        reweighted = F(0)
        for history, w in rows:
            h = sum(k == 'H' for k, _ in history)
            reweighted += w * target[h] / law[h]
        assert reweighted == 1
        total += len(rows); groups += len(quotient)
        graph_cases.append({'diploids': d, 'tetraploids': t,
                            'marked_histories': len(rows), 'unmarked_charts': len(quotient)})
    count_cases = 0
    for theta in [F(1, 7), F(1), F(7, 2)]:
        for a in [F(1, 3), F(2), F(5)]:
            for d in [1, 2, 5]:
                for t in range(9):
                    law = count_law(t, theta)
                    denom = F(1)
                    for i in range(t): denom *= theta + i
                    exact = [F(stirling(t, h)) * theta ** h / denom for h in range(t + 1)]
                    assert law == exact == list(direct_count_mass(d, t, a, theta))
                    assert sum(law) == 1 and all(x >= 0 for x in law)
                    if t: assert law[0] == 0 and all(x > 0 for x in law[1:])
                    count_cases += 1
    witness = next(iter(enumerate_histories(2, 2)))[0]
    assert isinstance(log_density(2, 2, witness, [0.1] * len(witness), 1.5, 2/3), float)
    result = {'status': 'passed', 'marked_histories': total, 'unmarked_charts': groups,
              'rational_count_parameter_cases': count_cases, 'graph_cases': graph_cases,
              'lean_compiled': False, 'comparator_run': False}
    print(json.dumps(result, indent=2))

if __name__ == '__main__': main()
