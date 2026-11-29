"""Exact finite laws and independent evaluation of the ancestry limit."""
from collections import defaultdict
from fractions import Fraction
from math import ceil, exp, sqrt


def frontier_laws(n):
    """Propagate occupied birth labels under independent parent choices."""
    states = {frozenset((j,)): Fraction(1, n) for j in range(1, n + 1)}
    result = {}
    for m in range(n, 1, -1):
        sizes = defaultdict(Fraction)
        after = defaultdict(Fraction)
        for old, prob in states.items():
            sizes[len(old)] += prob
            if m not in old:
                after[old] += prob
                continue
            base = old - {m}
            weight = prob / (m - 1) ** 2
            for i in range(1, m):
                for j in range(1, m):
                    after[base | {i, j}] += weight
        result[m] = dict(sizes)
        states = after
    return result


def backwards_laws(n, rational):
    """BLS Proposition 6.3, in the number of surviving-lineages coordinate."""
    one = Fraction(1) if rational else 1.0
    p = [0, one]
    for m in range(n, 1, -1):
        yield m, p
        largest = min(len(p), m - 1)
        nxt = [0] * (largest + 1)
        denom = m * (m - 1) ** 2
        for x, px in enumerate(p):
            if not px:
                continue
            up = px * x * (m - x) * (m - x - 1) / denom
            down = px * x * (x - 1) ** 2 / denom
            if up:
                nxt[x + 1] += up
            if down:
                nxt[x - 1] += down
            stay = px - (up + down)
            if x < len(nxt):
                nxt[x] += stay
            elif rational:
                assert stay == 0
        p = nxt


def survival(M, w):
    if w <= 0:
        return 1.0
    if w >= M:
        return 0.0
    return exp(-(M**2 * w) / (M - w))


def verify():
    for n in range(2, 11):
        exact = frontier_laws(n)
        for m, p in backwards_laws(n, rational=True):
            assert exact[m] == {i: value for i, value in enumerate(p) if value}
            assert sum(p) == 1
    print("Independent parent-label and backward-chain laws agree at every cut for 2–10 leaves.")
    for n in [100, 400, 1600, 6400]:
        sample = {ceil(sqrt(n) * M): M for M in (0.5, 1.0, 2.0)}
        max_error = 0.0
        for m, p in backwards_laws(n, rational=False):
            if m in sample:
                M = sample[m]
                for fraction in (0.2, 0.4, 0.6, 0.8):
                    w = M * fraction
                    finite = sum(px for x, px in enumerate(p) if x > w * sqrt(n))
                    max_error = max(max_error, abs(finite - survival(M, w)))
        print(f"n={n:4d}  maximum absolute survival error on twelve thresholds: {max_error:.5f}")


if __name__ == "__main__":
    verify()
