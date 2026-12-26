"""Exact checks for the quartet probabilities, clique graph, and Fitch scores."""
from fractions import Fraction as F
from itertools import combinations, product

STATES = tuple(range(4))
SPLITS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
PATTERNS = ((0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0))
ALL_SITES = tuple(product(STATES, repeat=4))


def trans(t, x, y):
    return (1 - t) / 4 + t * (x == y)


def site_prob(h, s, r, pattern):
    a, b, c, d = pattern
    return sum(trans(h, u, a) * trans(s, u, b) * trans(r, u, v) *
               trans(h, v, c) * trans(s, v, d)
               for u, v in product(STATES, repeat=2)) / 4


def mp_score(pattern, split):
    left, right = split
    return min(sum(pattern[i] != u for i in left) + (u != v) +
               sum(pattern[i] != v for i in right)
               for u, v in product(STATES, repeat=2))


def informative(pattern, split):
    (a, b), (c, d) = split
    return pattern[a] == pattern[b] and pattern[c] == pattern[d] and pattern[a] != pattern[c]


def check_parameters(h, s, r):
    first, wrong, third = [12 * site_prob(h, s, r, p) for p in PATTERNS]
    assert wrong - first == F(3, 16) * (r*(s-h)**2 - 2*(1-r)*h*s*(1+h*s))
    assert first - third == F(3, 8) * (1-r)*h*s*(1+h*s)
    assert wrong - third == F(3, 16) * r*(s-h)**2
    critical = 2*h*s*(1+h*s) / ((s-h)**2 + 2*h*s*(1+h*s))
    assert (first > wrong) == (r < critical)
    assert (first == wrong) == (r == critical)

    fidelity = {(0, 1): h*s, (0, 2): h*h*r, (0, 3): h*s*r,
                (1, 2): h*s*r, (1, 3): s*s*r, (2, 3): h*s}
    mismatch = {key: F(3, 4) * (1 - value) for key, value in fidelity.items()}
    assert all(x < mismatch[(0, 2)] for key, x in mismatch.items() if key != (0, 2))
    cutoff = sorted(mismatch.values())[-2]
    edges = {key for key, value in mismatch.items() if value <= cutoff}
    cliques = [frozenset(subset) for n in range(2, 5)
               for subset in combinations(STATES, n)
               if all(edge in edges for edge in combinations(subset, 2))]
    maximum = {s for s in cliques if not any(s < v for v in cliques)}
    assert maximum == {frozenset((0, 1, 3)), frozenset((1, 2, 3))}


def main():
    for pattern in ALL_SITES:
        scores = [mp_score(pattern, s) for s in SPLITS]
        flags = [informative(pattern, s) for s in SPLITS]
        assert len(set(score + flag for score, flag in zip(scores, flags))) == 1

    interior = (F(1, 4), F(7, 8), F(15, 16))
    full = {pattern: site_prob(*interior, pattern) for pattern in ALL_SITES}
    assert sum(full.values()) == 1
    for split, numerator in zip(SPLITS, (5583, 21945, 3945)):
        assert sum(p for x, p in full.items() if informative(x, split)) == F(numerator, 262144)

    cases = 0
    for h, s in combinations([F(i, 8) for i in range(1, 8)], 2):
        critical = 2*h*s*(1+h*s) / ((s-h)**2 + 2*h*s*(1+h*s))
        for r in (critical/2, critical, (1+critical)/2):
            check_parameters(h, s, r)
            cases += 1
    check_parameters(*interior)
    print(f"Verified all 256 site scores, the normalized rational witness, "
          f"and {cases + 1} exact parameter/threshold cases.")


if __name__ == "__main__":
    main()
