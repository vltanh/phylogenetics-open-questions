"""Compute STAR expectations by enumerating labelled Kingman merger histories."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations

from verify import ordinary_depth, prune
from transversal_star import transversal_star


def mergers(forest, k):
    """Continue uniform pair mergers until exactly k lineages remain."""
    n = len(forest)
    if n == k:
        yield forest, Q(1)
        return
    for i, j in combinations(range(n), 2):
        adjacent = (forest[i], forest[j])
        others = tuple(a for h, a in enumerate(forest) if h != i and h != j)
        for result, probability in mergers((*others, adjacent), k):
            yield result, probability * Q(2, n * (n - 1))


def branch(forest, x):
    """Finite branch with pair survival x."""
    if len(forest) == 2:
        counts = [1 - x, x]
    else:
        assert len(forest) == 3
        counts = [1 - 3 * x / 2 + x**3 / 2, 3 * (x - x**3) / 2, x**3]
    assert all(p >= 0 for p in counts) and sum(counts) == 1
    for k, p in enumerate(counts, 1):
        if p:
            for result, prob in mergers(forest, k):
                yield result, p * prob


def quartet(x, u=None):
    """Species tree ((A,B),(C,D)), with optional duplicate in A."""
    first = [(("A",), Q(1))] if u is None else branch(("A1", "A2"), u)
    for lineages, p in first:
        for ab, q in branch((*lineages, "B"), x):
            for cd, r in branch(("C", "D"), x):
                for (tree,), s in mergers(ab + cd, 1):
                    yield tree, p * q * r * s


def key(tree):
    if isinstance(tree, str):
        return tree[0]
    return "(" + ",".join(sorted(map(key, tree))) + ")"


def check(x, u):
    ordinary = defaultdict(Q)
    observed = defaultdict(Q)
    avg = defaultdict(Q)
    raw = defaultdict(Q)
    chosen = [defaultdict(Q), defaultdict(Q)]
    groups = {"A1": "A", "A2": "A", "B": "B", "C": "C", "D": "D"}
    pairs = list(combinations("ABCD", 2))
    for tree, p in quartet(x):
        ordinary[key(tree)] += p
        for i, j in pairs:
            avg[i, j] += p * 2 * (4 - ordinary_depth(tree, i, j))
    assert sum(ordinary.values()) == 1
    for tree, p in quartet(x, u):
        for index, a in enumerate(["A1", "A2"]):
            selected = prune(tree, {a, "B", "C", "D"})
            chosen[index][key(selected)] += p
        names, matrix = transversal_star(tree, groups)
        for i, j in pairs:
            observed[i, j] += p * matrix[names.index(i)][names.index(j)]
            for a in ["A1", "A2"]:
                first = a if i == "A" else i
                raw[i, j] += p * (5 - ordinary_depth(tree, first, j))
    assert chosen[0] == chosen[1] == ordinary
    assert observed == avg
    assert avg["A", "B"] == avg["C", "D"]
    assert avg["A", "C"] - avg["A", "B"] == 2 * (1 - x) * (x + 3) / 3
    observed_gap = raw["C", "D"] - raw["A", "B"]
    assert observed_gap == u * (1 - x) ** 2 * (5 * x**2 + 6 * x + 12) / 18
    if x < 1 and u > 0:
        assert observed_gap > 0 and avg["A", "C"] > avg["A", "B"]


def transition(n, x):
    """Solve the finite pure-death equations in powers of x = exp(-t)."""
    rates = [Q(k * (k - 1), 2) for k in range(n + 1)]
    row = {n: Q(1)}
    for k in reversed(range(1, n + 1)):
        if k < n:
            # Differentiate each power using the pair-merger rate equations.
            row = {m: a * rates[k + 1] / (rates[k] - rates[m]) for m, a in row.items()}
            row[k] = -sum(row.values())
        mass = sum(a * x ** int(rates[m]) for m, a in row.items())
        assert mass >= 0
        yield k, mass


def check_multiplicity(copies):
    x = Q(1, 12 * copies + 17)
    survival = Q(1, 2)
    gap = Q(0)
    for m, p in transition(copies, survival):
        if m == 1:
            continue
        labels = tuple(f"A{i}" for i in range(m)) + ("B",)
        ab = list(transition(m + 1, x))
        assert sum(q for _, q in ab) == 1 and 1 - ab[-1][1] < 3 * x
        total = cond_gap = Q(0)
        for k, q in ab:
            for forest, r in mergers(labels, k):
                for cd, s in branch(("C", "D"), x):
                    for (tree,), v in mergers(forest + cd, 1):
                        weight = q * r * s * v
                        total += weight
                        cond_gap += weight * (ordinary_depth(tree, "A0", "B")
                                              - ordinary_depth(tree, "C", "D"))
        assert total == 1 and cond_gap >= (1 - 4 * (3 * copies + 4) * x) / 3 > 0
        gap += p * cond_gap
    assert gap > 0


if __name__ == "__main__":
    # Each polynomial has degree at most four in x and one in u.
    for interior in map(Q, ["0", "1/5", "1/3", "1/2", "2/3", "4/5", "1"]):
        for pendant in map(Q, ["0", "2/5", "1"]):
            check(interior, pendant)
    for copies in (2, 3, 4):
        check_multiplicity(copies)
    print("Labelled merger laws, projected distances and scalar obstruction passed.")
