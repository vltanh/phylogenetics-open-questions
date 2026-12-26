"""Exact finite checks for the two-segment hard-vote model."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

EMISSION = (93, 17, 9, 9)
OTHER_EMISSION = (93, 9, 17, 9)


def cfn_probability(pattern, pendant, internal):
    result = F(1)
    for i, j in combinations(range(4), 2):
        result += pendant ** 2 * (1 if i // 2 == j // 2 else internal) * pattern[i] * pattern[j]
    result += pendant ** 4 * pattern[0] * pattern[1] * pattern[2] * pattern[3]
    return result / 16


def site_pattern_check():
    matches = [0, 0, 0, 0]
    for p in product((-1, 1), repeat=4):
        category = 0
        for i, (a, b, c, d) in enumerate(((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)), 1):
            if p[a] == p[b] and p[c] == p[d] and p[a] != p[c]:
                category = i
        mass = cfn_probability(p, F(1, 2), F(1, 2))
        matches[category] += mass
        if category == 0:
            assert mass == cfn_probability((p[0], p[2], p[1], p[3]), F(1, 2), F(1, 2))
    assert matches == [F(value, 128) for value in EMISSION]


def step(distribution, weights):
    out = defaultdict(int)
    a, b, c, d = weights
    for (i, j, k), mass in distribution.items():
        out[i, j, k] += a * mass
        out[i + 1, j, k] += b * mass
        out[i, j + 1, k] += c * mass
        out[i, j, k + 1] += d * mass
    return out


def winning_probability(distribution, index, length):
    weighted_wins = 0
    for counts, weight in distribution.items():
        score = counts[index]
        if score == max(counts):
            weighted_wins += weight * (6 // counts.count(score))
    return F(weighted_wins, 6 * 128 ** length)


def packed_probability(n, m, g, h, k):
    """Extract the integer digit that counts ties in sixths."""
    size = n + m
    base = 6 * (size + 1)**2 * 128**size + 1
    stride = 2 * size + 1
    i, j = [s for s in range(3) if s != k]
    wide = base**stride

    def site(label):
        weights = [17 if label == u else 9 for u in range(3)]
        return (93 * base * wide + weights[i] * base**2 * wide
                + weights[j] * base * wide**2 + weights[k])

    u = base * (base**size - 1) // (base - 1)
    v = wide * (wide**size - 1) // (wide - 1)
    value = site(g)**n * site(h)**m * (6*u*v + 3*u + 3*v + 2)
    digit = value // (base * wide)**size % base
    return F(digit, 6 * 128**size)


def channel(distribution, length):
    assert sum(distribution.values()) == 128**length
    probs = [winning_probability(distribution, i, length) for i in range(3)]
    assert sum(probs) == 1
    return probs


def law_check(clean, long, mixed, theta, rho, a, b, c):
    """Enumerate label pairs and vote pairs using the count-convolution channels."""
    labels = range(3)
    p = [(1 + 2*theta)/3, (1 - theta)/3, (1 - theta)/3]
    pooled = [F(0)]*3
    joint = defaultdict(F)
    for g, h in product(labels, repeat=2):
        mass = p[g] * ((1-rho)*p[h] + rho*(g == h))
        for i in labels:
            if g == h:
                pooled[i] += mass * long[(i-g) % 3]
            else:
                pooled[i] += mass * mixed[0 if i in (g, h) else 2]
            for j in labels:
                joint[i, j] += mass * clean[(i-g) % 3] * clean[(j-h) % 3]

    assert sum(pooled) == sum(joint.values()) == 1
    d = (1-rho)*b + rho*c
    assert pooled[0] - pooled[1] == theta*(d + (c-d)*theta)
    assert pooled[1] == pooled[2]
    separate = sum(q * ((i == 0) + (j == 0))/2 for (i, j), q in joint.items())
    assert separate == (1 + 2*theta*a)/3
    if theta > 0:
        assert pooled[0] > separate
    else:
        for (i, j), q in joint.items():
            assert q == (1-rho*a*a)/9 + (i == j)*rho*a*a/3
        for v in [(1, -1, 0), (0, 1, -1), (1, 0, -1)]:
            value = sum(q*(v[i] + v[j])**2 for (i, j), q in joint.items())
            assert value == 2*(1+rho*a*a)*sum(x*x for x in v)/3


def threshold(a, b, c, length):
    def advantage(rho):
        return ((1-rho)*b + rho*c)**2 * (1+rho*a*a) - 2*a*a

    assert 0 < a < b <= c
    assert advantage(F(1, 2)) > 0
    if length <= 6:
        assert advantage(0) > 0
        return None
    assert advantage(0) < 0
    lo, hi = 0, 500
    while hi - lo > 1:
        mid = (lo+hi)//2
        if advantage(F(mid, 1000)) > 0:
            hi = mid
        else:
            lo = mid
    assert advantage(F(lo, 1000)) < 0 < advantage(F(hi, 1000))
    return lo


def main():
    if not __debug__:
        raise RuntimeError("Run this script with assertions enabled.")
    site_pattern_check()
    clean = [{(0, 0, 0): 1}]
    for _ in range(30):
        clean.append(step(clean[-1], EMISSION))

    clean_laws = [channel(dist, length) for length, dist in enumerate(clean)]
    for length, q in enumerate(clean_laws):
        assert q[1] == q[2]
        assert q[0] == packed_probability(length, 0, 0, 0, 0)
        assert 1-q[0] <= 2*F(507, 512)**length

    bounds = {}
    for length in range(1, 16):
        mixed = clean[length]
        for _ in range(length):
            mixed = step(mixed, OTHER_EMISSION)
        short, long = clean_laws[length], clean_laws[2*length]
        mixed = channel(mixed, 2*length)
        assert mixed[0] == mixed[1]
        zeta = mixed[2]
        assert zeta == packed_probability(length, length, 0, 1, 2)
        assert zeta <= (F(507, 512)*F(515, 512))**length
        a = (3*short[0]-1)/2
        c = (3*long[0]-1)/2
        b = (2*c+1)/3 - zeta

        for theta, rho in product((F(0), F(1, 7), F(1)), (F(0), F(1, 2), F(1))):
            law_check(short, long, mixed, theta, rho, a, b, c)

        if length == 1:
            v = F(35, 128)
            assert b == (2-v)*a
            assert 2*v - v*v < 2*v

        t = threshold(a, b, c, length)
        if t is not None:
            bounds[length] = t

    paper = (Path(__file__).resolve().parents[1] / "docs/paper.tex").read_text()
    header = r"\ell & " + " & ".join(map(str, bounds)) + r"\\"
    values = r"u_\ell & " + " & ".join(map(str, bounds.values()))
    assert header + "\n" + values + "\n" in paper
    print("Verified the emission law, vote probabilities, copy model, thresholds and tie reversal.")


if __name__ == "__main__":
    main()
