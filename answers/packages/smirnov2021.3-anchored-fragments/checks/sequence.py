"""Seeded JC69 test with fixed masks and a nonoverlapping third fragment."""

from itertools import combinations
from math import exp, log1p
from random import Random

from placement import Backbone


def simulate(seed, sites, short_tip):
    rng = Random(seed)
    rates = {t: exp(-4 * t / 3) for t in (0.04, 0.08, 0.12, 0.20)}

    def edge(x, length):
        return x if rng.random() < rates[length] else rng.randrange(4)

    # The attachment lies halfway from vertex O to A.
    counts = {}
    for first in (True, False):
        pairs = list(combinations("ABCxy" if first else "ABCz", 2))
        changed = dict.fromkeys(pairs, 0)
        for _ in range(sites):
            center = rng.randrange(4)
            attachment = edge(center, 0.08)
            state = {"A": edge(attachment, 0.08), "B": edge(center, 0.08),
                     "C": edge(center, 0.08)}
            group = edge(attachment, 0.04)
            if first:
                cherry = edge(group, 0.12)
                state["x"] = edge(cherry, 0.08)
                state["y"] = edge(cherry, 0.08)
            else:
                state["z"] = edge(group, 0.04 if short_tip else 0.20)
            for pair in pairs:
                changed[pair] += state[pair[0]] != state[pair[1]]
        for p in pairs:
            diff, n = counts.get(p, (0, 0))
            counts[p] = diff + changed[p], n + sites

    def estimate(a, b):
        diff, n = counts[tuple(sorted((a, b)))]
        p = min(diff / n, 0.75 * (1 - exp(-4 * 0.5 / 3)))
        return -0.75 * log1p(-4 * p / 3)

    model = Backbone([("O", i) for i in "ABC"])
    result = model.recover("xyz", [("x", "y")], estimate, gap=0.08)
    [(_, tree, alternative)] = result["O", "A"]
    assert len(result) == 1
    assert (alternative is None) == short_tip
    if short_tip:
        assert {t.label for t in tree.children if not t.children} == {"z"}


if __name__ == "__main__":
    for short in (True, False):
        simulate(7401, 120000, short)
    print("The masked JC69 samples give the planted short-tip split and deep-tip ambiguity.")
