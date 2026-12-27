"""Exact checks of no-clock calibrations, sequential margins and joint tree risk."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import islice, product
from math import comb, prod

from calibrate import cutoff, crossing, rates, boundary, joint, kernels, increment


DNA = (F(1, 4),)*4
BINARY = (F(1, 2),)*2
UNEQUAL = (F(1, 2), F(1, 3), F(1, 6))
Q4 = [(0, 1, 2, 3)]
E4 = [(4, 0), (4, 1), (4, 5), (5, 2), (5, 3)]
Q5 = [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 4), (0, 2, 3, 4), (1, 2, 3, 4)]
E5 = [(6, 5), (5, 0), (5, 1), (6, 2), (6, 7), (7, 3), (7, 4)]


def critical_values():
    # Felsenstein (1988), Table 1, first two no-clock thresholds.
    sizes = [2, 3, 4, 5, 10, 13, 15, 20, 25, 30, 40, 50, 100, 200, 500, 1000, 2000, 5000, 10000]
    all_sites = [2, 3, 3, 3, 5, 6, 6, 8, 9, 10, 13, 15, 26, 48, 109, 209, 405, 984, 1940]
    variable = [2, 3, 3, 4, 5, 6, 7, 8, 9, 11, 13, 16, 28, 50, 116, 222, 431, 1048, 2067]
    for b, values in zip(rates(DNA), [all_sites, variable]):
        assert [cutoff(n, b, F(1, 20)) for n in sizes] == values
        for n in range(16):
            h = cutoff(n, b, F(1, 20))
            terms = [comb(n, k)*b**k*(1-b)**(n-k) for k in range(n+1)]
            assert sum(terms[h:]) <= F(1, 20) < sum(terms[h-1:])


def parsimony():
    def score(a, b, c, d):
        return min((i != a)+(i != b)+(i != j)+(j != c)+(j != d)
                   for i, j in product(range(4), repeat=2))

    for a, b, c, d in product(range(4), repeat=4):
        base = score(a, b, c, d)
        assert increment(a, b, c, d) == (base-score(a, c, b, d), base-score(a, d, b, c))


def sequential(pi):
    for varying in (False, True):
        b = rates(pi)[varying]
        laws = list(kernels(E4, range(4), Q4, pi, varying))
        assert max(sum(v for step, v in law.items() if max(step) == 1) for law in laws) == b
        for schedule in ([1], [3, 2, 2], [3, 3, 4, 3]):
            exact = F(0)
            for bits in product((0, 1), repeat=len(schedule)):
                if any(sum(bits[:i]) >= h for i, h in enumerate(schedule, 1)):
                    exact += prod(b if bit else 1-b for bit in bits)
            assert crossing(b, schedule) == exact
            assert joint(E4, range(4), Q4, pi, schedule, varying) == exact
        for u in (2, F(7, 6)):
            hs = list(islice(boundary(b, F(1, 20), u), 80))
            assert crossing(b, hs) <= F(1, 20)


def direct_tree(varying):
    """An independent Markov calculation for the all-success example."""
    actions = []
    for flags in product((0, 1), repeat=len(E5)):
        counts = Counter()
        for fresh in product(range(4), repeat=sum(flags)):
            color, it = {6: 0}, iter(fresh)
            for flag, (parent, child) in zip(flags, E5):
                color[child] = next(it) if flag else color[parent]
            if varying and len({color[i] for i in range(5)}) == 1:
                continue
            hits = set()
            for i, (a, b, c, d) in enumerate(Q5):
                if color[a] == color[c] != color[b] == color[d]:
                    hits.add(2*i)
                if color[a] == color[d] != color[b] == color[c]:
                    hits.add(2*i+1)
            counts[frozenset(hits)] += 1
        if counts:
            actions.append({s: F(w, counts.total()) for s, w in counts.items()})

    @lru_cache(None)
    def go(n, possible):
        if n == 0 or not possible:
            return F(bool(possible))
        return max(sum(mass*go(n-1, possible & s) for s, mass in law.items()) for law in actions)

    return go(3, frozenset(range(2*len(Q5))))


if __name__ == "__main__":
    assert rates(DNA) == (F(3, 16), F(1, 5))
    assert rates(BINARY) == (F(1, 4), F(1, 3))
    assert rates([1]) == (0, None)
    critical_values()
    parsimony()
    for pi in (BINARY, UNEQUAL, DNA):
        sequential(pi)
    assert crossing(F(3, 16), [2, 2, 4, 5, 3]) == F(70911, 1048576) > F(1, 20)
    for flag, answer in [(False, F(3375, 131072)), (True, F(6646, 231525))]:
        assert direct_tree(flag) == joint(E5, range(5), Q5, DNA, [3, 3, 3], flag) == answer
    print("Cutoffs, parsimony, adaptive crossing and joint Markov checks passed.")
