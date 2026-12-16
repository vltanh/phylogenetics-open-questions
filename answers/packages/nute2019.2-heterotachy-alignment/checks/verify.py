"""Exact rational checks for the quartet heterotachy and decoding example."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod, exp, fsum

import simulate as sim

LEAVES = tuple(range(4))
SHIFTS = tuple(product((-1, 1), repeat=3))


def kernel(pi, edge, a, b):
    return pi[b] + edge * (int(a == b) - pi[b])


def joint_weights(pi, internal):
    return {
        (a, b): pi[a] * kernel(pi, internal, a, b)
        for a, b in product(range(len(pi)), repeat=2)
    }


def emission(pi, joint, rates, pattern):
    return sum(
        mass * prod(
            kernel(pi, rates[i], a if i < 2 else b, x)
            for i, x in zip(LEAVES, pattern)
        )
        for (a, b), mass in joint.items()
    )


def mixed_rates(base, delta, parity):
    for three in SHIFTS:
        signs = (*three, parity * prod(three))
        yield tuple(u + d * z for u, d, z in zip(base, delta, signs))


def interaction(pi, joint, delta, pattern):
    return prod(delta) * sum(
        mass * prod(
            int((a if i < 2 else b) == x) - pi[x]
            for i, x in zip(LEAVES, pattern)
        )
        for (a, b), mass in joint.items()
    )


def marginal(law, leaves):
    out = {}
    for pattern, mass in law.items():
        partial = tuple(pattern[i] for i in leaves)
        out[partial] = out.get(partial, 0) + mass
    return out


def check(pi, all_patterns=True):
    joint = joint_weights(pi, F(3, 5))
    base = (F(1, 2), F(5, 8), F(3, 4), F(1, 3))
    delta = (F(1, 4), F(1, 8), F(1, 5), F(1, 4))
    assert sum(joint.values()) == 1
    x0 = (0, 0, 0, 0)
    patterns = list(product(range(len(pi)), repeat=4)) if all_patterns else [x0]
    base_law = {x: emission(pi, joint, base, x) for x in patterns}
    mixtures = {}
    for parity in (-1, 1):
        rates = tuple(mixed_rates(base, delta, parity))
        assert all(0 < u < 1 for rate in rates for u in rate)
        mixture = {
            x: sum(emission(pi, joint, rate, x) for rate in rates) / 8
            for x in patterns
        }
        for x, value in mixture.items():
            assert value == base_law[x] + parity * interaction(pi, joint, delta, x)
        if all_patterns:
            assert sum(mixture.values()) == 1
            for size in range(4):
                for leaves in combinations(LEAVES, size):
                    assert marginal(mixture, leaves) == marginal(base_law, leaves)
        mixtures[parity] = mixture

    p = base_law[x0]
    d = mixtures[1][x0] - p
    v = pi[0] ** 4
    alpha = v / (v + p + d / 2)
    assert d > 0
    assert mixtures[-1][x0] < p
    assert alpha * p < (1 - alpha) * v < alpha * mixtures[1][x0]

    if all_patterns:
        gap = 0
        for x in patterns:
            unrelated = (1 - alpha) * prod(pi[t] for t in x)
            correct_homologous = alpha * mixtures[1][x]
            fitted_homologous = alpha * base_law[x]
            # Scores are four times the posterior mass for the two possible outputs.
            correct_loss = min(unrelated, correct_homologous)
            fitted_loss = unrelated if fitted_homologous > unrelated else correct_homologous
            gap += fitted_loss - correct_loss
        assert gap >= alpha * d / 2
    print(f"alphabet {len(pi)}, constant-pattern shift {d}")


def transition_checks():
    for strength in (0., 2., 4.):
        for favored in sim.AA:
            pi = sim.distribution(None, favored, strength, 0)
            equilibrium = [exp(strength if x == favored else 0)/(19+exp(strength)) for x in sim.AA]
            assert max(abs(a-b) for a,b in zip(pi,equilibrium)) < 1e-14

            def matrix(t):
                return [sim.distribution(x, favored, strength, t) for x in sim.AA]

            a,b,ab = map(matrix,(sim.PENDANT,sim.INNER,sim.PENDANT+sim.INNER))
            for i,j in product(range(20),repeat=2):
                assert abs(a[i][j]*pi[i]-a[j][i]*pi[j]) < 1e-14
                assert abs(ab[i][j]-fsum(a[i][k]*b[k][j] for k in range(20))) < 1e-14
                if strength==0:
                    assert abs(a[i][j]-(.05+.55*((i==j)-.05))) < 1e-14
    for rep in range(sim.REPLICATES):
        masks = {tuple(tuple(c=='-' for c in row) for row in sim.generate(rep,m).values())
                 for m in sim.REGIMES}
        assert len(masks)==1
    u,d = F(55,100),F(42,100)
    prob = [F(1,20)+F(19,20)*(u+i*d)*(u+j*d) for i,j in product((-1,1),repeat=2)]
    assert sum(prob)/4 == (1+19*u*u)/20
    cov = sum(x*x for x in prob)/4-(sum(prob)/4)**2
    assert cov == F(19,20)**2*(2*u*u*d*d+d**4)
    print('Sister-match covariance in a block', cov, float(cov))


if __name__ == "__main__":
    transition_checks()
    check((F(1, 3), F(2, 3)))
    check((F(1, 2), F(1, 3), F(1, 6)))
    check((F(1, 4),) * 4)
    check((F(1, 20),) * 20, all_patterns=False)
