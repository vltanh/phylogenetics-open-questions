#!/usr/bin/env python3
"""Independent finite oracles; these are evidence, not a proof of all inputs."""

from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from collinear import Anchor, solve, verify_certificate, profile_anchors


def oracle(k, anchors, gains):
    """Enumerate literal chains and score their union, never suffix formulas."""
    aa = sorted(set(anchors))
    best = F(0)
    enumerated = 0
    for mask in range(1 << len(aa)):
        chain = [a for i, a in enumerate(aa) if mask & (1 << i)]
        legal = True
        for x, y in zip(chain, chain[1:]):
            ordered = x.q < y.q and x.r < y.r
            disjoint = x.q + k <= y.q and x.r + k <= y.r
            collinear = y.q - x.q == y.r - x.r
            if not ordered or not (disjoint or collinear):
                legal = False
                break
        if not legal:
            continue
        mapped = {(a.q + t, a.r + t) for a in chain for t in range(k)}
        assert len({q for q, r in mapped}) == len(mapped)
        assert len({r for q, r in mapped}) == len(mapped)
        seq = sorted(mapped)
        assert all(s[1] < t[1] for s, t in zip(seq, seq[1:]))
        value = sum((gains[q][r] for q, r in mapped), F(0))
        best = max(best, value)
        enumerated += 1
    return best, enumerated


def check_chaining():
    rng = random.Random(20261129)
    cases = chains = 0
    for k in range(1, 5):
        grid = [Anchor(i, j) for i in range(6) for j in range(6)]
        for count in range(11):
            for _ in range(8):
                aa = rng.sample(grid, count)
                gains = [[F(rng.randrange(-9, 10), rng.randrange(1, 6))
                          for j in range(10)] for i in range(10)]
                f = lambda q, r: gains[q][r]
                result = solve(k, aa, f)
                verify_certificate(result, f)
                expected, traversed = oracle(k, aa, gains)
                assert result.score == expected, (k, aa, result, expected)
                cases += 1
                chains += traversed
    # Adjacent overlapping anchors contribute three cells, not four.
    overlap = solve(2, [Anchor(0, 0), Anchor(1, 1)], lambda q, r: F(1))
    assert overlap.score == 3 and len(overlap.sites) == 3
    # Duplicate anchors, zero gain, all-negative scores and a large coordinate gap.
    for k, aa, gain in [
        (2, [Anchor(0, 0)] * 4, lambda q, r: F(0)),
        (3, [Anchor(0, 0), Anchor(1, 1)], lambda q, r: F(-1)),
        (2, [Anchor(0, 0), Anchor(100000000, 100000000)], lambda q, r: F(1)),
    ]:
        answer = solve(k, aa, gain)
        verify_certificate(answer, gain)
        cases += 1
    # A changed table entry must fail the independent certificate checker.
    overlap.values[-1] -= 1
    try:
        verify_certificate(overlap, lambda q, r: F(1))
    except AssertionError:
        pass
    else:
        raise AssertionError("certificate corruption was not detected")
    print(f"Chaining: {cases} instances, {chains} literal feasible chains; corruption rejected.")


def profile(seq):
    return [{a: F(1, 2) if a == c else F(1, 6) for a in "ACGT"} for c in seq]


def database(p, k):
    result = {}
    for word in product("ACGT", repeat=k):
        scores = []
        for j in range(len(p) - k + 1):
            value = F(1)
            for t, a in enumerate(word):
                value *= p[j + t][a]
            scores.append(value)
        result[word] = max(scores)
    return result


def check_profiles():
    words = 0
    for k in range(1, 6):
        s = "A" * k + "C" + "A" * (k - 1)
        t = "A" * (k - 1) + "C" + "A" * k
        ps, pt = profile(s), profile(t)
        ds, dt = database(ps, k), database(pt, k)
        assert ds == dt
        words += len(ds)
        assert all(all(p > 0 for p in row.values()) and sum(row.values()) == 1
                   for row in ps + pt)
        # Exact-match anchors are selected by a strict threshold between the
        # largest mismatching and the matching word probability.
        cutoff = (F(1, 2)**k + F(1, 6) * F(1, 2)**(k - 1)) / 2
        aa_s = profile_anchors(s, ps, k, cutoff)
        aa_t = profile_anchors(s, pt, k, cutoff)
        gain = lambda q, r: F(1)
        rs, rt = solve(k, aa_s, gain), solve(k, aa_t, gain)
        verify_certificate(rs, gain)
        verify_certificate(rt, gain)
        assert rs.score == 2 * k and rt.score == 2 * k - 1
        assert rs.score > rt.score
    print(f"Profiles: {words} complete k-mer scores checked for k=1..5; positive rows normalized.")
    print("Exact-match anchor adapter: 10 source-profile solves/certificates; expected coverage gap observed.")


if __name__ == "__main__":
    check_chaining()
    check_profiles()
