"""Check exact margins, sharp ties and expanded population laws."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
import re

from rooted import (MATCHING as R_MATCH, GREEDY as R_ORDER, SURVIVAL as R_SURV,
                    rooted, restricted_histories)
from verify import (MATCHING, GREEDY, SURVIVAL, distribution, unroot,
                    split_distribution, root_population, population)

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "lean" / "GreedyAnomaly"


def check_table(p, code):
    path = LIB / ("Rooted.lean" if code == "rooted" else "Table.lean")
    rows = [(int(t), Q(int(n), int(d))) for t, n, d in
            re.findall(r"\((\d+), \(?(\d+) / (\d+)\)?\)", path.read_text())]
    expected = [(sum(1 << s for s in t), w) for t, w in sorted(p.items())]
    assert rows == expected


def legal_universe():
    masks = [s for s in range(32) if 2 <= s.bit_count() <= 4]
    return {t for t in combinations(masks, 3)
            if all((a & b) in (0, a, b) for a, b in combinations(t, 2))}


def extreme_ties(p, m, order):
    r = tuple(sorted(order))
    q = split_distribution(p)
    gap = p[m] - p[r]
    assert min(p[m] - p[t] for t in p if t != m) == gap > Q(1, 250)
    assert gap <= min(q[order[0]] - q[order[1]], q[order[1]] - q[order[2]],
                      q[order[2]] - max(q[i] for i in q if i not in order),
                      p[m], q[order[2]], 1 - q[order[0]])
    perturbed = p.copy()
    perturbed[m] -= gap / 2
    perturbed[r] += gap / 2
    assert min(perturbed.values()) >= 0 and sum(perturbed.values()) == 1
    assert sum(abs(perturbed[t] - v) for t, v in p.items()) == gap
    assert perturbed[m] == perturbed[r]
    eps = gap / (1 + gap)
    mixed = {t: (1 - eps) * v + eps * (t == r) for t, v in p.items()}
    assert sum(mixed.values()) == 1 and mixed[m] == mixed[r]


def grafted(leaf_count, xs):
    """Replace a by the cherry of a and one new leaf at the original root."""
    tips = list(1 << i for i in range(leaf_count))
    new = 1 << leaf_count
    forced = 1 | new
    full = (new << 1) - 1
    states = Counter({(tuple(tips[-2:]), frozenset()): Q(1)})
    for x, next_leaf in zip(xs, reversed(tips[:-2]), strict=True):
        states = population(states, x)
        if next_leaf != 1:
            states = Counter({((next_leaf,) + lines, cs): v
                              for (lines, cs), v in states.items()})
    incoming = population({((1, new), frozenset()): Q(1)}, Q(1, 1000))
    law = Counter()
    successful = Counter()
    for (arrivals, ag), prob in incoming.items():
        joined = Counter({(lines + arrivals, cs | ag): v * prob
                          for (lines, cs), v in states.items()})
        for tree, v in root_population(joined).items():
            if leaf_count == 5:
                topology = tuple(sorted(tree - {full}))
            else:
                topology = tuple(sorted({full ^ s if s & 32 else s for s in tree
                                         if 2 <= s.bit_count() <= leaf_count - 1}))
            assert len(topology) == 4
            law[topology] += v
            if len(arrivals) == 1:
                successful[topology] += v
    assert sum(law.values()) == 1 and min(law.values()) > 0
    return law, successful


def check_expansion(p, m, order, n, xs):
    new = 1 << n
    forced = 1 | new

    def lift(s):
        return s | new if s & 1 else s

    def graft(t):
        return tuple(sorted([forced, *map(lift, t)]))

    law, ok = grafted(n, xs)
    assert ok == {graft(t): Q(999, 1000) * v for t, v in p.items()}
    assert len(ok) == len(p)
    assert all(law[graft(m)] > w for t, w in law.items() if t != graft(m))
    q = split_distribution(law)
    top = sorted(q, key=q.get, reverse=True)
    assert top[:4] == [forced, *map(lift, order)]
    assert all(q[i] > q[j] for i, j in zip(top[:4], top[1:5]))
    assert tuple(sorted(top[:4])) != graft(m)
    assert tuple(sorted(top[:4])) in law


def main():
    u, r = distribution(), rooted()
    distinct = Counter()
    for t, p in restricted_histories(63, SURVIVAL):
        distinct[unroot(t)] += p
    assert u == distinct
    assert set(u) == set(r) == legal_universe()
    for law, m, order, n, xs, name in [(r, R_MATCH, R_ORDER, 5, R_SURV, "rooted"),
                                        (u, MATCHING, GREEDY, 6, SURVIVAL, "unrooted")]:
        check_table(law, name)
        extreme_ties(law, m, order)
        check_expansion(law, m, order, n, xs)
    cert = json.loads((ROOT / "checks" / "certificate.json").read_text())
    q = split_distribution(u)
    assert q[12] - q[7] == Q(8824929383439570, 1907348632812500000)
    assert Q(cert["modal_gap"]) == Q(18398747622174389, 4291534423828125000)
    print("History recursion, Lean tables, sharp ties and expanded trees passed.")


if __name__ == "__main__":
    main()
