"""Independent raw alignment and cut oracles for all three results."""
from functools import cache
from itertools import combinations, product
from random import Random
from anchor import binary_alignment, contract_isolating, energy, gadget, labeling


def grid(words, pairs):
    @cache
    def dp(state):
        available = [i for i, (p, w) in enumerate(zip(state, words)) if p < len(w)]
        if not available:
            return 0
        best = None
        for size in range(1, len(available) + 1):
            for chosen in combinations(available, size):
                step = list(state)
                col = [None] * len(words)
                for i in chosen:
                    col[i] = words[i][state[i]]
                    step[i] += 1
                cost = sum(d(col[i], col[j]) for (i, j), d in pairs.items())
                val = cost + dp(tuple(step))
                best = val if best is None else min(best, val)
        return best
    return dp((0,) * len(words))


def graph_cost(f, edges):
    return sum(f[u] != f[v] for u, v in edges)


def cut_opt(n, edges):
    return min(graph_cost((0, 1, 2) + suffix, edges) for suffix in product(range(3), repeat=n-3))


def unit(x, y):
    return int(x != y)


def check():
    rng = Random(176)
    counts = [0, 0, 0, 0]
    for _ in range(160):
        n = rng.randrange(1, 5)
        anchor = "".join(rng.choices("012", k=rng.randrange(1, 5)))
        singleton = rng.choices("012", k=n)
        pairs = {}
        for i, j in combinations(range(n + 1), 2):
            if rng.randrange(5):
                points = dict(zip([None, "0", "1", "2"], rng.sample(range(11), 4)))
                w = rng.randrange(1, 6)
                pairs[i, j] = lambda x, y, p=points, w=w: w * abs(p[x] - p[y])
        expect = grid([anchor] + singleton, pairs)
        params = labeling(anchor, singleton, pairs)
        assert expect == min(energy(params, f) for f in product(range(len(params[0])), repeat=n))
        counts[0] += 1
        if len(set(anchor)) <= 2:
            actual, cols = binary_alignment(anchor, singleton, pairs)
            assert actual == expect == sum(d(c[i], c[j]) for c in cols for (i, j), d in pairs.items())
            assert ["".join(c[i] for c in cols if c[i] is not None) for i in range(n+1)] == [anchor] + singleton
            counts[1] += 1
    for _ in range(100):
        n = rng.randrange(3, 7)
        orig = [e for e in combinations(range(n), 2) if rng.randrange(3) == 0]
        if orig and rng.randrange(2):
            orig.append(rng.choice(orig))
        h, edges, owner = contract_isolating(n, orig)
        opt = cut_opt(n, orig)
        assert cut_opt(h, edges) == opt
        rows, supported, degree = gadget(h, edges)
        assert len(set(supported)) == len(supported)
        assert sum(degree) <= 2 * opt
        base = sum(2 * d * (2 + int(i != 0)) for i, d in enumerate(degree))
        assert base + 2 * opt <= 14 * opt
        params = labeling("012", rows, {p: unit for p in supported})
        best = None
        for labels in product(range(3), repeat=h):
            f = list(labels) + [labels[u] for u, v in edges]
            for t, d in enumerate(degree):
                f.extend([labels[t]] * (2*d))
            observed = energy(params, f)
            expected = base + 2*graph_cost(labels, edges) + sum(2*d for t,d in enumerate(degree) if labels[t] != t)
            assert observed == expected
            fixed = [0, 1, 2] + list(labels[3:])
            assert base + 2*graph_cost([fixed[a] for a in owner], orig) <= observed
            best = observed if best is None else min(best, observed)
            counts[3] += 1
        assert best == base + 2*opt
        counts[2] += 1
    rows, support, deg = gadget(3, [(0, 1)])
    base = sum(2*d*(2 + int(i != 0)) for i, d in enumerate(deg))
    assert grid(["012"] + rows, {p: unit for p in support}) == base + 2
    print(f"{counts[0]} raw grids, {counts[1]} exact cuts, {counts[2]} contractions, "
          f"{counts[3]} reduction labelings, one full-gadget raw grid passed")


if __name__ == "__main__":
    check()
