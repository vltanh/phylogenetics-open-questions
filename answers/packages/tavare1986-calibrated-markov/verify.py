"""Check clock calibration and the covariance using a directed four-state example."""

from itertools import product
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
