"""Compute the rooted caterpillar law by two independent history enumerations."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
import json
from math import comb, prod
from pathlib import Path

from verify import population, root_population, split_distribution, topologies

SURVIVAL = (Q(4, 9), Q(29, 30), Q(3, 4))
MATCHING = (24, 28, 30)
GREEDY = (24, 30, 6)


def rooted(xs=SURVIVAL):
    states = Counter({((8, 16), frozenset()): Q(1)})
    for x, leaf in zip(xs, (4, 2, 1), strict=True):
        states = population(states, x)
        states = Counter({((leaf,) + lines, clades): p
                          for (lines, clades), p in states.items()})
    return {tuple(sorted(clades - {31})): p for clades, p in root_population(states).items()}


@cache
def coefficients(a, b):
    """Solve f' = f(a,b+1) − choose(b,2) f with f(0) = [a=b]."""
    rate = comb(b, 2)
    if a == b:
        return {rate: Q(1)}
    terms = {k: v / (rate - k) for k, v in coefficients(a, b + 1).items()}
    terms[rate] = -sum(terms.values())
    return terms


def branch_prob(a, b, x):
    return sum(v * x**k for k, v in coefficients(a, b).items())


def restricted_histories(leaves, xs):
    """Filter pair choices by the clade set of each target topology."""
    n = len(xs) + 2
    assert leaves == 2**n - 1
    for tree in topologies(leaves):
        @cache
        def finish(i, active, start_size):
            count = len(active)
            if i == len(xs):
                if count == 1:
                    return Q(1, prod(comb(j, 2) for j in range(2, start_size + 1)))
                total = Q(0)
            else:
                new_leaf = 1 << (n - 3 - i)
                total = (branch_prob(start_size, count, xs[i]) *
                         finish(i + 1, active | {new_leaf}, count + 1))
            for u, v in combinations(active, 2):
                if (u | v) in tree:
                    total += finish(i, (active - {u, v}) | {u | v}, start_size)
            return total

        yield tree, finish(0, frozenset([1 << (n - 2), 1 << (n - 1)]), 2)


def certificate(xs=SURVIVAL):
    p = rooted(xs)
    assert p == {tuple(sorted(t - {31})): mass for t, mass in restricted_histories(31, xs)}
    assert sum(p.values()) == 1 and min(p.values()) > 0
    q = split_distribution(p)
    assert len(q) == 25 and len(p) == 105
    chosen = []
    for s in sorted(q, key=q.get, reverse=True):
        if all((s & t) in (0, s, t) for t in chosen):
            chosen.append(s)
    assert tuple(chosen) == GREEDY and tuple(sorted(chosen)) != MATCHING
    alternate = tuple(sorted(chosen))
    assert max(p[t] for t in p if t != MATCHING) == p[alternate]
    assert sorted(q, key=q.get, reverse=True)[:4] == [*GREEDY, 28]
    gap = p[MATCHING] - p[alternate]
    assert Q(1, 250) < gap < min(q[24] - q[30], q[30] - q[6], q[6] - q[28])
    assert gap < min(p[MATCHING], q[6], 1 - q[24])
    return {
        "taxa": list("abcde"), "species_tree": "(a,(b,(c,(d,e))))",
        "survival_probabilities": list(map(str, xs)),
        "probabilities": [{"clades": t, "p": str(p[t])} for t in sorted(p)],
        "clade_probabilities": {str(s): str(q[s]) for s in sorted(q)},
        "matching": MATCHING, "greedy": GREEDY, "modal_gap": str(gap),
    }


if __name__ == "__main__":
    target = json.loads(Path(__file__).with_name("rooted.json").read_text())
    assert json.loads(json.dumps(certificate())) == target
    print("Rooted law, mode, clade order and decisive gaps passed.")
