"""Finite trajectory and exact probability checks for simultaneous decisions."""

from fractions import Fraction as F
from itertools import product
from math import comb
from directions import DIRECTIONS, crosses, infer, retained


def star(n, error):
    # Both quartets return the same uniform label at each independent locus.
    # With the budget divided by two, their crossing events are identical.
    live = {(0, 0, 0): 1}
    for size in range(1, n + 1):
        nxt = {}
        for counts, paths in live.items():
            for z in range(3):
                state = tuple(x + (k == z) for k, x in enumerate(counts))
                nxt[state] = nxt.get(state, 0) + paths
        live = {c: p for c, p in nxt.items()
                if not crosses(max(c), min(c), size, error / 12)}
    return 1 - F(sum(live.values()), 3**n)


def run():
    for counts in product(range(4), repeat=3):
        signs = {(i, j) for i, j in DIRECTIONS if counts[i] > counts[j]}
        answer = retained(signs)
        assert answer["star"] == (len(set(counts)) == 1)
        for r in range(3):
            minor = [counts[i] for i in range(3) if i != r]
            assert (r in answer["tree_rays"]) == (minor[0] == minor[1] <= counts[r])
        for mask in range(1 << len(signs)):
            partial = {e for k, e in enumerate(sorted(signs)) if mask & (1 << k)}
            assert set(answer["tree_rays"]) <= set(retained(partial)["tree_rays"])
    for a, b in product(range(31), repeat=2):
        for budget in (F(1, 120), F(1, 6)):
            exact = any((1 + x)**a * (1 - x)**b * x * budget >= 1
                        for x in [F(1, 2**j) for j in range(1, (a + b).bit_length() + 1)])
            assert exact == crosses(a, b, a + b, budget)
    error = F(1, 20)
    alarm = star(50, error)
    assert 0 < alarm <= error
    for series, want in [([0, 1, 2] * 50, [0, 1, 2]),
                         ([0, 1, 0, 2, 0] * 50, [0]), ([0, 1] * 50, [])]:
        data = {"quartets": ["x", "y"], "loci": [{"x": z, "y": z} for z in series]}
        answer = infer(data, error)["quartets"]
        assert answer["x"] == answer["y"] and answer["x"]["tree_rays"] == want
    b, n, p = F(1, 4), 120, F(7, 8)
    delta = error * b / 6
    assert 2*p - 1 == 3*b
    miss = sum(comb(n, a) * p**a * (1-p)**(n-a) for a in range(n+1)
               if delta * (1+b)**a * (1-b)**(n-a) < 1)
    bound = (1-b*b)**n / delta
    assert 0 < miss <= bound < 1
    print(f"shared star alarm {alarm} = {float(alarm):.10f}")
    print(f"fixed comparison miss {float(miss):.10g} <= {float(bound):.10g}")


if __name__ == "__main__":
    run()
