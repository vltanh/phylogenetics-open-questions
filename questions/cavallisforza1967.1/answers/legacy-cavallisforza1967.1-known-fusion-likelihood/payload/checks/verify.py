from fractions import Fraction
from itertools import combinations, product
from random import Random
from fusion import calculate, enumerate_all, founder_kernel, minimum_donors, fit_grid


def verify():
    rng = Random(1967)
    cases = 0
    for n in range(2, 8):
        for _ in range(10):
            graph = [()]
            for v in range(1, n):
                count = 2 if v >= 2 and rng.random() < .6 else 1
                graph.append(tuple(rng.sample(range(v), count)))
            state_space = tuple(range(3))
            observed = {i: rng.choice(state_space) for i in range(n) if rng.random() < .5}
            emission = lambda i, x: int(observed.get(i, x) == x)
            kernel = founder_kernel(2, Fraction(2, 5))
            donors = minimum_donors(graph)
            best = next(k for k in range(n+1) if any(
                all(len(p) == 1 or set(p) & set(s) for p in graph[1:])
                for s in combinations(range(n), k)))
            assert len(donors) == best
            expected = enumerate_all(graph, state_space, kernel, emission)
            assert calculate(graph, state_space, kernel, emission, donors) == expected
            cases += 1
    # Complete child state observation distinguishes frequency mixing followed by
    # two draws from choosing a parent once for the entire child.
    kernel = founder_kernel(2, Fraction(1, 2))
    assert kernel(2, (0, 2), 1) == Fraction(1, 2)
    assert (kernel(2, (0,), 1) + kernel(2, (2,), 1))/2 == 0
    for a, b, c, d in product(range(4), repeat=4):
        if a == b or c == d:
            continue
        graph = [(), (0,), (0,), (0,), (a,b), (c,d)]
        assert len(minimum_donors(graph)) == (1 if {a,b} & {c,d} else 2)
    graph = [(), (0,), (0,1)]
    event = lambda v,x: int(v != 2 or x == 1)
    _, lo, hi = fit_grid(graph, 2, event, 8)
    for i in range(43):
        value = enumerate_all(graph, range(3), founder_kernel(2,Fraction(i,42)), event)
        assert value <= hi
    assert 0 <= lo <= hi <= 1
    print(f"{cases} likelihoods equal full assignment sums; donor minima and pulse tests passed.")


if __name__ == "__main__":
    verify()
