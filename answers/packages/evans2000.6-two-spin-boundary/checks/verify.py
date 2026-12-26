"""Compare the pair inequality and screening statements with direct Gibbs enumeration."""

from itertools import combinations, product
from math import exp, log


def states(edges, n, strength):
    weights = [(s, exp(sum(strength[i % len(strength)] * s[a] * s[b]
                             for i, (a, b) in enumerate(edges))))
               for s in product((-1, 1), repeat=n)]
    z = sum(w for _, w in weights)
    return [(s, w / z) for s, w in weights]


def information(law, x, observed):
    joint = {}
    obs = {}
    for spins, mass in law:
        y = tuple(spins[i] for i in observed)
        joint[spins[x], y] = joint.get((spins[x], y), 0) + mass
        obs[y] = obs.get(y, 0) + mass
    return sum(p * log(2 * p / obs[y]) for (_, y), p in joint.items())


def phi(t):
    return ((1 + t) * log(1 + t) + (1 - t) * log(1 - t)) / 2


def check(edges, n, all_sets):
    tests = 0
    for strength in [(0.22,), (0.04, 0.58, 0.17)]:
        law = states(edges, n, strength)
        for x in range(n):
            outside = [i for i in range(n) if i != x]
            for y, z in combinations(outside, 2):
                b = sum(p * s[x] * s[y] for s, p in law)
                c = sum(p * s[x] * s[z] for s, p in law)
                assert information(law, x, [y, z]) <= phi(b) + phi(c) - phi(b*c) + 1e-12
                tests += 1
            if all_sets:
                for k in range(1, n):
                    for w in combinations(outside, k):
                        assert information(law, x, w) <= sum(information(law, x, [i]) for i in w) + 1e-12
                        tests += 1
    return tests


if __name__ == "__main__":
    total = 0
    for n in range(3, 9):
        total += check([(i, (i+1) % n) for i in range(n)], n, True)
    total += check([(0,1),(1,2),(2,0),(2,3),(3,4),(4,2),(4,5)], 6, True)
    total += check(list(combinations(range(6), 2)), 6, False)
    print(f"Passed {total} direct finite Gibbs comparisons.")
