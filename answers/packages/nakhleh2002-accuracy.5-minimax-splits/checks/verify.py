from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import comb


@cache
def rooted_profiles(s):
    if s == 1:
        return {()}
    result = set()
    for a in range(1, s // 2 + 1):
        for left, right in product(rooted_profiles(a), rooted_profiles(s - a)):
            result.add(tuple(sorted((*left, *right, s))))
    return result


def unrooted_profiles(n):
    return {tuple(sorted(min(a, n - a) for a in p[:-1]))
            for p in rooted_profiles(n - 1)}


def overlap(n, a, b):
    ca, cb = Counter(a), Counter(b)
    return sum(F(ca[s] * cb[s] * (1 + (2 * s == n)), comb(n, s))
               for s in ca)


def optimal_against_path(n):
    dp = [F(0)] * n
    for size in range(2, n):
        weight = F(2, comb(n, size)) if size < n - 1 else F(0)
        dp[size] = weight + max(dp[i] + dp[size - i] for i in range(1, size))
    return dp[n - 1]


def check_minimax():
    for n in range(4, 19):
        profiles = sorted(unrooted_profiles(n))
        path = tuple(sorted(min(i, n - i) for i in range(2, n - 1)))
        optimum = optimal_against_path(n)
        assert max(overlap(n, s, path) for s in profiles) == optimum
        maximizers = [s for s in profiles if overlap(n, s, path) == optimum]
        for s in maximizers:
            assert min(overlap(n, s, t) for t in profiles) == optimum
        if n >= 6:
            floor = F(2 * (n // 2), comb(n, 2))
            ceiling = floor + F(2 * (n - 3 - n // 2), comb(n, 3))
            assert floor <= optimum <= ceiling
    print("No-data saddle point and exact dynamic program verified for 4–18 leaves.")


def transition(q, strength, a, b):
    return (1 - strength) / q + strength * (a == b)


def conditioned_law(q, theta, phi, root, cherry):
    states = range(q)
    lone = next(i for i in range(3) if i not in cherry)
    a, b = cherry
    return {
        z: transition(q, theta * phi, root, z[lone]) * sum(
            transition(q, phi, root, u)
            * transition(q, theta, u, z[a]) * transition(q, theta, u, z[b])
            for u in states
        )
        for z in product(states, repeat=3)
    }


def independent_star(q, theta, phi, root):
    return {z: transition(q, theta * phi, root, z[0])
            * transition(q, theta * phi, root, z[1])
            * transition(q, theta * phi, root, z[2])
            for z in product(range(q), repeat=3)}


def check_laws():
    cherries = tuple(combinations(range(3), 2))
    for q, (theta, phi) in product(range(2, 6),
                                    [(F(1, 2), F(3, 4)), (F(1, 4), F(9, 10)), (F(3, 4), F(1, 2))]):
        delta = theta ** 2 * (1 - phi ** 2)
        b = (1 - theta) / q
        for root in range(q):
            permutation = {i: (i - root) % q for i in range(q)}
            star = independent_star(q, theta, phi, root)
            laws = []
            for cherry in cherries:
                law = conditioned_law(q, theta, phi, root, cherry)
                base = conditioned_law(q, theta, phi, 0, cherry)
                laws.append(law)
                assert sum(law.values()) == 1
                assert min(law.values()) >= b ** 3
                assert all(p == base[tuple(permutation[i] for i in z)] for z, p in law.items())
                assert sum(abs(p - star[z]) for z, p in law.items()) == 2 * F(q - 1, q) * delta
                a, b_cherry = cherry
                c = next(j for j in range(3) if j not in cherry)
                gap = sum(p * (int(z[a] != z[c]) - int(z[a] != z[b_cherry])) for z, p in law.items())
                assert gap == F(q - 1, q) * delta
            for left, right in permutations(laws, 2):
                chi_squared = sum((p - right[z]) ** 2 / right[z] for z, p in left.items())
                assert chi_squared <= (4 * F(q - 1, q) * delta) ** 2 / b ** 3
    print("Root-conditioned laws, mismatch gap, and chi-square bounds verified over exact rationals.")


def map_error(laws):
    return 1 - sum(max(law[z] for law in laws) for z in laws[0]) / len(laws)


def check_product_tail():
    q = 2
    theta, phi = F(2, 3), F(3, 4)
    laws = [conditioned_law(q, theta, phi, 0, c) for c in combinations(range(3), 2)]
    g = 3
    p = map_error(laws)
    mixture = {z: sum(law[z] for law in laws) / 3 for z in laws[0]}
    distribution = [F(0)] * (g + 1)
    for observed in product(mixture, repeat=g):
        posterior_error = [1 - max(law[z] for law in laws) / (3 * mixture[z]) for z in observed]
        weight = mixture[observed[0]] * mixture[observed[1]] * mixture[observed[2]]
        for wrong in product([False, True], repeat=g):
            likelihood = weight
            for is_wrong, conditional in zip(wrong, posterior_error):
                likelihood *= conditional if is_wrong else 1 - conditional
            distribution[sum(wrong)] += likelihood
    assert distribution == [comb(g, k) * p ** k * (1 - p) ** (g - k) for k in range(g + 1)]
    print("The exact oracle error-count law matches the binomial distribution.")


if __name__ == "__main__":
    check_minimax()
    check_laws()
    check_product_tail()
