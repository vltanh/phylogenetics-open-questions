from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random
from calibrate import binomial, calibrate, threshold_for_alpha, upper_chord


def brute_envelope(v, m):
    candidates = [v[int(m)] for _ in [0] if m.denominator == 1]
    candidates.extend(
        ((b - m) * v[a] + (m - a) * v[b]) / (b - a)
        for a in range(len(v))
        for b in range(a + 1, len(v))
        if a <= m <= b
    )
    return max(candidates)


def oracle(blocks, k, s=0):
    if not blocks:
        return F(s >= k)
    b, q = blocks[0]
    return brute_envelope([oracle(blocks[1:], k, s + i) for i in range(b + 1)], b * q)


def corner_masses(mask, p):
    # Parent indices: internal root 0, internal child 1, leaves 2..5.
    edge = ((0, 2), (0, 3), (0, 1), (1, 4), (1, 5))
    comp = list(range(6))
    for i, (u, v) in enumerate(edge):
        if not mask >> i & 1:
            a, b = comp[u], comp[v]
            comp = [a if x == b else x for x in comp]
    lab = [sorted(set(comp)).index(x) for x in comp]
    w, var, wrong_a, truth = F(0), F(0), F(0), F(0)
    for assignment in product((0, 1), repeat=len(set(comp))):
        prob = p ** sum(assignment) * (1 - p) ** (len(assignment) - sum(assignment))
        a, b, c, d = (assignment[lab[i]] for i in (2, 3, 4, 5))
        var += prob * (len({a, b, c, d}) > 1)
        wa = a == c and b == d and a != b
        wb = a == d and b == c and a != b
        w += prob * (wa or wb)
        wrong_a += prob * wa
        truth += prob * (a == b and c == d and a != c)
    return w, var, wrong_a, truth


def run():
    rng = Random(1981)
    for _ in range(400):
        n = rng.randint(1, 10)
        m = F(rng.randint(0, n * 7), 7)
        v = [F(rng.randint(-3, 10), rng.randint(1, 7)) for _ in range(n + 1)]
        ans, (a, b, p) = upper_chord(v, m)
        assert (
            ans == brute_envelope(v, m) == (1 - p) * v[a] + p * v[b]
            and (1 - p) * a + p * b == m
        )
    count = 0
    for sizes in ((1,), (2,), (1, 1, 1), (2, 2), (1, 3, 2), (3, 1, 3), (3, 4, 2)):
        for q in (F(0), F(1, 4), F(1, 3), F(1)):
            modules = [(b, q) for b in sizes]
            for k in range(sum(sizes) + 2):
                value, pol = calibrate(modules, k, policy=True)
                assert value == oracle(modules, k)
                states = {0: F(1)}
                for layer in pol:
                    nxt = {}
                    for s, mass in states.items():
                        a, b, p = layer[s]
                        for h, p0 in ((a, 1 - p), (b, p)):
                            nxt[s + h] = nxt.get(s + h, 0) + mass * p0
                    states = nxt
                assert value == sum(p for s, p in states.items() if s >= k)
                count += 1
    for n in range(1, 10):
        for k in range(1, n + 1):
            q = F(1, 4)
            assert calibrate([(1, q)] * n, k) == binomial(n, q, k)
            assert calibrate([(n, q)], k) == min(1, F(n * q, k))
    for p in (F(0), F(1, 11), F(1, 3), F(1, 2), F(3, 4), F(1)):
        for mask in range(32):
            w, v, wa, t = corner_masses(mask, p)
            assert w <= p * (1 - p) and 3 * w <= v
    assert any(
        corner_masses(mask, F(1, 2)) == (F(1, 4), F(3, 4), F(1, 4), 0)
        for mask in range(32)
    )
    # A cyclic contiguous activation interval preserves the binomial total,
    # but makes two neighbors positively correlated for b=4.
    b = 4
    q = F(1, 4)
    joint = sum(
        comb(b, j)
        * q**j
        * (1 - q) ** (b - j)
        * F(sum(all((i - r) % b < j for i in (0, 1)) for r in range(b)), b)
        for j in range(b + 1)
    )
    assert joint == q * q + F(1, 2) * q * q * (1 - q) ** 2
    print(
        400,
        "concave envelopes;",
        count,
        "exact policy/LP comparisons; 192 quartet corner laws",
    )
    print("Adjacent four-character wrong-support probability:", joint)


if __name__ == "__main__":
    run()
