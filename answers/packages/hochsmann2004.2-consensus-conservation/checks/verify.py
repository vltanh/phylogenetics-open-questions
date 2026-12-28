"""Exact finite checks for weighted consensus, matched conservation and tree covariance."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, exp, prod


def base(label):
    return "B", label, ()


def pairing(label, *children):
    return "P", label, children


def project(forest, kept):
    """Delete P-nodes by splicing their ordered children into the forest."""
    result = []
    for kind, label, children in forest:
        new_children = project(children, kept)
        if kind == "P" and label not in kept:
            result.extend(new_children)
        else:
            result.append((kind, label, new_children))
    return tuple(result)


def compatible(forest):
    for kind, _, children in forest:
        if kind == "P":
            if len(children) < 2 or children[0][0] != "B" or children[-1][0] != "B":
                return False
        if not compatible(children):
            return False
    return True


def supported_score(nodes, support, alpha=0):
    return sum((support[p] - alpha for p in nodes), Q(0))


def best_profiles(family, support, alpha=0):
    values = [(t, supported_score(t, support, alpha)) for t in family]
    best = max(s for _, s in values)
    return [t for t, s in values if s == best]


def verify_profile():
    b = [base(str(i)) for i in range(12)]
    profile = (
        pairing("b", pairing("a", *b[:5]), b[5]),
        pairing("c", *b[6:]),
    )
    all_sets = [frozenset(t) for k in range(4) for t in combinations("abc", k)]
    family = [t for t in all_sets if compatible(project(profile, t))]
    assert frozenset("a") in family and frozenset("b") in family
    assert frozenset("ab") not in family
    assert frozenset("ac") in family and frozenset("bc") in family
    sign_checks = 0
    for raw in product((Q(1, 4), Q(1, 2), Q(3, 4)), repeat=3):
        support = dict(zip("abc", raw))
        positive = frozenset(p for p in support if support[p] > Q(1, 2))
        if Q(1, 2) not in raw and positive in family:
            assert best_profiles(family, support, Q(1, 2)) == [positive]
            sign_checks += 1
    return family, sign_checks


def majority(n, p):
    wins = Q(0)
    for k in range(n + 1):
        if 2 * k >= n:
            tie = Q(1, 2) if 2 * k == n else Q(1)
            wins += tie * comb(n, k) * p**k * (1 - p)**(n - k)
    return wins


def verify_spurious(family):
    checks = 0
    for n, eps in product(range(1, 10), (Q(1, 12), Q(1, 5), Q(2, 5))):
        exact_recovery = score_mean = Q(0)
        half_display = Q(0)
        for k in range(n + 1):
            mass = comb(n, k) * eps**k * (1 - eps)**(n - k)
            support = {"a": Q(1), "b": Q(0), "c": Q(k, n)}
            selected = min(best_profiles(family, support), key=len)
            assert selected == (frozenset("a") if k == 0 else frozenset("ac"))
            exact_recovery += mass * (selected == frozenset("a"))
            score_mean += mass * Q(2 * ("a" in selected), 1 + len(selected))
            half_display += mass * (2 * k >= n)
        assert exact_recovery == (1 - eps)**n
        assert score_mean == exact_recovery + Q(2, 3) * (1 - exact_recovery)
        assert float(half_display) <= exp(-2 * n * float(Q(1, 2) - eps)**2) + 1e-12
        checks += 1
    return checks


def verify_weighted():
    checks = 0
    for n, p, heavy in product(range(1, 9), (Q(2, 3), Q(3, 4), Q(7, 8)), (1, 3, 8)):
        raw = [heavy] + [1] * (n - 1)
        weights = [Q(w, sum(raw)) for w in raw]
        observed = []
        failure_probability = Q(0)
        for votes in product((0, 1), repeat=n):
            mass = p**sum(votes) * (1 - p)**(n - sum(votes))
            weighted_support = sum(v * w for v, w in zip(votes, weights))
            observed.append((mass, weighted_support))
            failure_probability += mass * (weighted_support <= Q(1, 2))
        assert sum(mass * supp for mass, supp in observed) == p
        sqweights = sum(w * w for w in weights)
        variance = sum(mass * (supp - p)**2 for mass, supp in observed)
        assert variance == p * (1 - p) * sqweights
        assert float(failure_probability) <= exp(float(-2 * (p - Q(1, 2))**2 / sqweights)) + 1e-12
        checks += 1
    return checks


def kernel(a, b, retention):
    return retention * (a == b) + (1 - retention) / 4


def fold(x):
    return int(x < 2)


def joint_agreement_law(ancestor, retention, n):
    distribution = defaultdict(Q)
    correct = Q(0)
    dyads = tuple(combinations(range(n), 2))
    for x in product(range(4), repeat=n):
        weight = prod(kernel(ancestor, a, retention) for a in x)
        predicted = tuple(map(fold, x))
        seq_identity = tuple(int(x[i] == x[j]) for i, j in dyads)
        structure_agreement = tuple(int(predicted[i] == predicted[j]) for i, j in dyads)
        distribution[seq_identity, structure_agreement] += weight
        votes = sum(predicted)
        if 2 * votes >= n:
            correct += weight * (Q(1, 2) if 2 * votes == n else Q(1))
    return distribution, correct


def verify_matched():
    checks = 0
    for n in range(2, 7):
        last_good = Q(0)
        last_bad = Q(1)
        for retention in (Q(0), Q(1, 5), Q(1, 2), Q(4, 5), Q(1)):
            good, accuracy_good = joint_agreement_law(0, retention, n)
            bad, accuracy_bad = joint_agreement_law(2, retention, n)
            assert good == bad
            assert sum(good.values()) == 1
            assert accuracy_good == majority(n, (1 + retention) / 2)
            assert accuracy_bad == majority(n, (1 - retention) / 2)
            assert accuracy_good + accuracy_bad == 1
            assert last_good < accuracy_good and accuracy_bad < last_bad
            mean_identity = sum(mass * Q(sum(ids), len(ids)) for (ids, _), mass in good.items())
            assert mean_identity == Q(1, 4) + Q(3, 4) * retention**2
            last_good, last_bad = accuracy_good, accuracy_bad
            checks += 1
    return checks


def verify_tree():
    checks = 0
    # Root 0, hidden node 1, leaves 2, 3 and 4.
    edges = ((0, 1), (1, 2), (1, 3), (0, 4))
    weights = (Q(1, 2), Q(1, 3), Q(1, 6))
    for retentions in product((Q(1, 3), Q(4, 5)), repeat=len(edges)):
        expectations = defaultdict(Q)
        for x in product(range(4), repeat=5):
            weight = Q(1, 4) * prod(kernel(x[a], x[b], rho)
                                   for (a, b), rho in zip(edges, retentions))
            g = tuple(map(fold, x[2:]))
            for i, j in product(range(3), repeat=2):
                expectations[i, j] += weight * g[i] * g[j]
        a, b, c, d = retentions
        attenuations = ((1, b * c, b * a * d), (c * b, 1, c * a * d), (d * a * b, d * a * c, 1))
        for i, j in product(range(3), repeat=2):
            assert expectations[i, j] - Q(1, 4) == Q(1, 4) * attenuations[i][j]
            checks += 1
        weighted_variance = sum(weights[i] * weights[j] * (expectations[i, j] - Q(1, 4))
                                for i, j in product(range(3), repeat=2))
        assert weighted_variance == Q(1, 4) * sum(
            weights[i] * weights[j] * attenuations[i][j] for i, j in product(range(3), repeat=2))
    return checks


if __name__ == "__main__":
    family, signs = verify_profile()
    spurious = verify_spurious(family)
    weighted = verify_weighted()
    matched = verify_matched()
    cov = verify_tree()
    print(f"Verified {signs} compatible sign checks, {spurious} false-pair scenarios, "
          f"{weighted} weighted vote laws, {matched} matched-conservation distributions, "
          f"and {cov} phylogenetic covariance entries.")
