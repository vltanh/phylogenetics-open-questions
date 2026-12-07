"""Exact arithmetic checks of the local rates, stationary flux and pruning."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial

marks = tuple(product(range(2), repeat=2))
state_prior = (F(2, 5), F(3, 5))
transition = ((F(7, 10), F(3, 10)), (F(1, 5), F(4, 5)))
emission = ((F(2, 3), F(1, 3)), (F(1, 5), F(4, 5)))
death = (F(3), F(1))
sub_scale = (F(3, 2), F(3, 4))
switch = F(2, 5)
rho = F(1, 3)


def length_mass(n):
    return (1 - rho) * rho**n


def mass(word):
    weight = length_mass(len(word))
    previous = None
    for category, letter in word:
        law = state_prior if previous is None else transition[previous]
        weight *= law[category] * emission[category][letter]
        previous = category
    return weight


def gap_ratio(word, j, category):
    if not word:
        return state_prior[category]
    if j == 0:
        right = word[0][0]
        return state_prior[category] * transition[category][right] / state_prior[right]
    left = word[j - 1][0]
    if j == len(word):
        return transition[left][category]
    right = word[j][0]
    return transition[left][category] * transition[category][right] / transition[left][right]


def rates(word):
    out = defaultdict(F)
    for j in range(len(word) + 1):
        for category, letter in marks:
            dest = word[:j] + ((category, letter),) + word[j:]
            out[dest] += rho * death[category] * gap_ratio(word, j, category) * emission[category][letter]
    for j, (category, letter) in enumerate(word):
        removed = word[:j] + word[j + 1:]
        out[removed] += death[category]
        weights = tuple(gap_ratio(removed, j, k) * emission[k][letter] for k in range(2))
        new = 1 - category
        out[removed[:j] + ((new, letter),) + removed[j:]] += switch * weights[new] / sum(weights)
        new_letter = 1 - letter
        out[removed[:j] + ((category, new_letter),) + removed[j:]] += (
            sub_scale[category] * emission[category][new_letter]
        )
    return out


def words_of(n):
    return tuple(product(marks, repeat=n))


def words_through(n):
    return tuple(w for k in range(n + 1) for w in words_of(k))


def check_balance_and_flux():
    assert all(sum(state_prior[k] * transition[k][j] for k in range(2)) == state_prior[j]
               for j in range(2))
    comparisons = 0
    for n in range(5):
        assert sum(map(mass, words_of(n))) == length_mass(n)
        upwards = F(0)
        for x in words_of(n):
            for y, rate in rates(x).items():
                assert rate > 0
                assert mass(x) * rate == mass(y) * rates(y)[x]
                comparisons += 1
                if len(y) == n + 1:
                    upwards += mass(x) * rate
        mean_death = sum(a * d for a, d in zip(state_prior, death))
        assert upwards == (n + 1) * length_mass(n + 1) * mean_death
    return comparisons


def cut_rows(M, t, max_terms=12):
    """Bounds on the short-time killed transition matrix by uniformization."""
    words = words_through(M)
    local = {u: rates(u) for u in words}
    depart = {u: sum(local[u].values()) for u in words}
    omega = max(depart.values())
    z = omega * t
    assert 0 < z <= 1
    P = {u: {v: (1 - depart[u] / omega if u == v else local[u].get(v, F(0)) / omega)
             for v in words} for u in words}
    assert all(min(row.values()) >= 0 and sum(row.values()) <= 1 for row in P.values())

    # An odd cutoff in the alternating series bounds exp(-z) from below.
    exp_low = sum((-z)**k / factorial(k) for k in range(25 + 1))
    exp_hi = exp_low + z**26 / factorial(26)
    powers = {u: {v: F(u == v) for v in words} for u in words}
    kept = {u: row.copy() for u, row in powers.items()}
    for k in range(1, max_terms + 1):
        powers = {u: {v: sum(powers[u][s] * P[s][v] for s in words) for v in words}
                  for u in words}
        for u, v in product(words, repeat=2):
            kept[u][v] += powers[u][v] * z**k / factorial(k)
    low = {u: {v: p * exp_low for v, p in row.items()} for u, row in kept.items()}
    poisson_tail_bound = 1 - exp_low * sum(z**k / factorial(k) for k in range(max_terms + 1))
    error = poisson_tail_bound + (exp_hi - exp_low) * sum(
        z**k / factorial(k) for k in range(max_terms + 1)
    )
    return low, error


def observed(word):
    return tuple(a for _, a in word)


def prune_star(rows, first, second):
    words = tuple(rows)
    return sum(
        mass(root)
        * sum(rows[root][u] for u in words if observed(u) == first)
        * sum(rows[root][v] for v in words if observed(v) == second)
        for root in words
    )


def check_pruning():
    t = F(1, 50)
    cut1, err1 = cut_rows(1, t)
    cut2, err2 = cut_rows(2, t)
    targets = ((), (0,), (1,))
    for a, b in product(targets, repeat=2):
        L1 = prune_star(cut1, a, b)
        by_assignments = sum(mass(r) * cut1[r][u] * cut1[r][v]
                             for r, u, v in product(cut1, repeat=3)
                             if observed(u) == a and observed(v) == b)
        assert L1 == by_assignments
        L2 = prune_star(cut2, a, b)
        flux_err = rho**2 + 2 * t * 2 * length_mass(2) * sum(
            p * d for p, d in zip(state_prior, death)
        )
        assert L1 <= L2 + 2 * err2
        assert L2 <= L1 + flux_err + 2 * err1
    return len(targets)**2


if __name__ == "__main__":
    print(f"{check_balance_and_flux()} exact rate comparisons and 5 stationary flux sums")
    print(f"{check_pruning()} exact short-time likelihood comparisons")
