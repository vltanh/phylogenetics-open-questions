"""Check clock calibration, the covariance and substitution-class formulas."""

from fractions import Fraction
from itertools import combinations, product
from math import isclose

from estimate import date_nodes

states = range(4)
step = [[(4, 2, 1, 1)[(j - i) % 4] for j in states] for i in states]
two = [[sum(step[i][k] * step[k][j] for k in states) for j in states] for i in states]
counts = {(a, b, c): sum(two[i][a] * step[i][j] * step[j][b] * step[j][c]
                          for i, j in product(states, repeat=2))
          for a, b, c in product(states, repeat=3)}
nodes = {"root": [(0, 1), (0, 2)], "sisters": [(1, 2)]}
ages, cov = date_nodes(counts, nodes, "root", 80.0)
assert ages["root"] == 80 and isclose(ages["sisters"], 40.0, abs_tol=1e-10)
assert cov["root", "sisters"] == cov["root", "root"] == 0
assert cov["sisters", "sisters"] > 0

# Independent finite differences of the whole dating function test the site influences.
n = sum(counts.values())
influences = []
expanded = {p: m * 100 for p, m in counts.items()}
baseline = date_nodes(expanded, nodes, "root", 80.0)[0]["sisters"]
for p in counts:
    expanded[p] += 1
    changed = date_nodes(expanded, nodes, "root", 80.0)[0]["sisters"]
    influences.append((changed - baseline) * (100 * n + 1))
    expanded[p] -= 1
mean = sum(c * x for c, x in zip(counts.values(), influences)) / n
var = sum(c * (x - mean) ** 2 for c, x in zip(counts.values(), influences)) / (n * (n - 1))
assert isclose(var, cov["sisters", "sisters"], rel_tol=1e-5)
print("Recovered ages 80 and 40. Covariance agrees with 64 single-column perturbations.")

# Reversible test kernels with distinct stationary weights and off-diagonal rates.
pi = tuple(Fraction(i, 10) for i in range(1, 5))
unordered = list(combinations(states, 2))
transitions = {(0, 2), (2, 0), (1, 3), (3, 1)}
transversions = [(i, j) for i, j in product(states, repeat=2)
                if i != j and (i, j) not in transitions]
for weights in product((1, 3), repeat=len(unordered)):
    exchangeability = dict(zip(unordered, weights))
    rate = [[exchangeability[tuple(sorted((i, j)))] * pi[j] if i != j else 0
             for j in states] for i in states]
    for i in states:
        rate[i][i] = -sum(rate[i])
    exposure = Fraction(1, 1 + max(-rate[i][i] for i in states))
    kernel = [[int(i == j) + exposure * rate[i][j] for j in states] for i in states]
    jumps = sum(pi[i] * rate[i][j] for i, j in transitions)
    swaps = sum(pi[i] * rate[i][j] for i, j in transversions)
    outgoing = -sum(pi[i] * rate[i][i] for i in states)
    assert jumps + swaps == outgoing
    assert (exposure * jumps + exposure * swaps) / (exposure * outgoing) == 1
    for i, j in product(states, repeat=2):
        joint = sum(pi[x] * kernel[x][i] * kernel[x][j] for x in states)
        through = pi[i] * sum(kernel[i][x] * kernel[x][j] for x in states)
        assert joint == through

# Kimura rates 3 and 1 at log(2)/4 give spectral values 1/2 and 1/4.
u, v = Fraction(1, 2), Fraction(1, 4)
transition = (1 + u - 2 * v) / 4
transversion = (1 - u) / 4
assert transition / (transition + 2 * transversion) == Fraction(1, 2)
assert Fraction(3, 3 + 2 * 1) == Fraction(3, 5)
print("Passed 64 reversible flux partitions, 1024 pair-table identities and the Kimura witness.")
