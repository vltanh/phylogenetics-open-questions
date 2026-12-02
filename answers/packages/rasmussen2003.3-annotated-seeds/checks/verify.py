"""Exact finite HMM counts and high-precision likelihood certificates."""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product
from random import Random


def dec(q):
    return Decimal(q.numerator) / Decimal(q.denominator)


def log(q):
    return dec(q).ln()


def divergence(p, q):
    return sum(dec(a) * log(a / b) for a, b in zip(p, q) if a)


def path_weights(obs, rows):
    scores = {}
    for path in product((0, 1), repeat=len(obs)):
        used = Counter({(0, path[0]): 1})
        for i, state in enumerate(path):
            used[3 + state, obs[i]] += 1
            if i:
                used[1 + path[i - 1], state] += 1
        weight = Q(1)
        for (r, k), count in used.items():
            weight *= rows[r][k] ** count
        scores[path] = weight, used
    return scores


def forward(obs, rows, anchors):
    p = tuple(rows[0][k] * rows[3 + k][obs[0]] * (anchors.get(0, k) == k)
              for k in range(2))
    for j in range(1, len(obs)):
        p = tuple(sum(p[s] * rows[1 + s][k] for s in range(2))
                  * rows[3 + k][obs[j]] * (anchors.get(j, k) == k) for k in range(2))
    return sum(p)


def stats(obs, rows, anchors, eta):
    joint = path_weights(obs, rows)
    mass = sum(weight for weight, _ in joint.values())
    keep = [path for path in joint if all(path[i] == s for i, s in anchors.items())]
    restricted = sum(joint[path][0] for path in keep)
    assert mass == forward(obs, rows, {})
    assert restricted == forward(obs, rows, anchors)
    gamma = restricted / mass
    p = {path: weight / mass for path, (weight, _) in joint.items()}
    q = {path: (1 - eta) * value + (eta * value / gamma if path in keep else 0)
         for path, value in p.items()}
    assert sum(q.values()) == 1
    ev_mass = gamma + eta * (1 - gamma)
    entropy = divergence((ev_mass, 1 - ev_mass), (gamma, 1 - gamma))
    assert abs(entropy - divergence(q.values(), p.values())) < Decimal("1e-65")
    stats = Counter()
    for path, weight in q.items():
        for component, visits in joint[path][1].items():
            stats[component] += weight * visits
    return mass, entropy, q, stats


def aggregate(data, rows, eta):
    counts = Counter()
    results = []
    for obs, anchors in data:
        mass, entropy, q, expected = stats(obs, rows, anchors, eta)
        counts.update(expected)
        results.append((mass, entropy, q))
    return results, counts


def seed(rows, counts, kappa):
    return tuple(tuple((counts[r, k] + kappa * v)
                       / (sum(counts[r, j] for j in range(len(row))) + kappa)
                       for k, v in enumerate(row))
                 for r, row in enumerate(rows))


def expectation(base, new, counts):
    return sum(dec(value) * log(new[r][k] / base[r][k]) for (r, k), value in counts.items())


def verify_bound(data, base, new, results, counts):
    expected = expectation(base, new, counts)
    penalty = sum(item[1] for item in results)
    gap = Decimal(0)
    actual = Decimal(0)
    for (obs, _), (old, _, q) in zip(data, results):
        weights = path_weights(obs, new)
        likelihood = sum(v for v, _ in weights.values())
        actual += log(likelihood / old)
        gap += divergence(q.values(), (weights[path][0] / likelihood for path in q))
    bound = expected - penalty
    assert abs(actual - bound - gap) < Decimal("1e-64")
    assert bound <= actual + Decimal("1e-64")
    return actual, bound


def run():
    rng = Random(2869)
    ntests = accepted = declined = 0
    def raw_rows():
        first = [Q(rng.randrange(1, 24), 24) for _ in range(5)]
        return tuple((mean, 1 - mean) for mean in first)
    with localcontext() as context:
        context.prec = 80
        for _ in range(80):
            base = raw_rows()
            data = []
            for length in (1, 2, 3, 4):
                obs = tuple(rng.randrange(2) for _ in range(length))
                anchors = {i: rng.randrange(2) for i in range(length) if rng.randrange(3) == 0}
                data.append((obs, anchors))
            for eta in (Q(0), Q(1, 3), Q(3, 4), Q(1)):
                results, counts = aggregate(data, base, eta)
                kappa = Q(2, 3)
                candidate = seed(base, counts, kappa)
                assert all(sum(row) == 1 and min(row) > 0 for row in candidate)
                row_penalty = dec(kappa) * sum(divergence(old, new) for old, new in zip(base, candidate))
                assert row_penalty <= expectation(base, candidate, counts) + Decimal("1e-64")
                actual, bound = verify_bound(data, base, candidate, results, counts)
                verify_bound(data, base, raw_rows(), results, counts)
                if bound >= 0:
                    assert actual >= 0
                    accepted += 1
                else:
                    declined += 1
                ntests += 2
        assert (Q(3, 4) * Q(1, 10) + Q(1, 4) * Q(9, 10)) == Q(3, 10)
        assert log(Q(3, 2)) - log(Q(10)) < 0
    print(f"{ntests} finite HMM certificate comparisons; {accepted} accepted and {declined} declined seeds")


if __name__ == "__main__":
    run()
