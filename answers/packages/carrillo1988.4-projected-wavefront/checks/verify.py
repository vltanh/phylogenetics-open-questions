"""Full grid oracle independent of diagonal pruning and score layers."""
from itertools import product, combinations
from random import Random
from wave import align, table, prepare


def unit(x, y):
    return int(x != y)


def dense(words, prices):
    lengths = tuple(map(len, words))
    values = {}
    for p in product(*(range(n + 1) for n in lengths)):
        if not any(p):
            values[p] = 0
            continue
        options = []
        for step in product(*[(0, 1) if z else (0,) for z in p]):
            if not any(step):
                continue
            before = tuple(z - s for z, s in zip(p, step))
            col = tuple(w[z] if take else None for w, z, take in zip(words, before, step))
            options.append(values[before] + sum(d(col[i], col[j]) for (i, j), d in prices.items()))
        values[p] = min(options)
    return values[lengths]


def main():
    from collections import Counter
    rng = Random(324)
    ncheck, passed = 0, 0
    counts = Counter()
    examples = list(product(["", "0", "1", "00", "01", "10", "11"], repeat=3))
    examples += [tuple("".join(rng.choices("012", k=rng.randrange(1, 6)))
                       for _ in range(rng.choice([2, 3, 4]))) for _ in range(100)]
    for case, w in enumerate(examples):
        prices = {}
        for pair in combinations(range(len(w)), 2):
            g = 1 if case < 343 else rng.randint(1, 4)
            right = 1 if case < 343 else rng.randint(1, 4)
            mut = 1 if case < 343 else rng.randint(1, 7)
            reverse = 1 if case < 343 else rng.randint(1, 7)
            def price(x, y, left=g, right=right, mut=mut, reverse=reverse):
                if x == y:
                    return 0
                if x is None:
                    return right
                if y is None:
                    return left
                return mut if x < y else reverse
            prices[pair] = price
        opt = dense(w, prices)
        for u in [opt - 1, opt, opt + 5]:
            value, cols, stat = align(w, prices, u)
            counts.update(stat)
            assert value == (opt if u >= opt else None), (w, u, value, opt)
            if value is not None:
                assert ["".join(c[i] for c in cols if c[i] is not None) for i in range(len(w))] == list(w)
                assert sum(d(c[i], c[j]) for c in cols for (i, j), d in prices.items()) == opt
                allowed = prepare(w, prices, u)
                pos = [0] * len(w)
                for col in cols:
                    pos = [z + (a is not None) for z, a in zip(pos, col)]
                    assert allowed(pos)
                passed += 1
            ncheck += 1
    assert counts["rejected"] and counts["covered"]
    tree = {None: 0, "a": 1, "z": 2}
    price = lambda x, y: abs(tree[x] - tree[y])
    assert table("az", "z", price)[-1][-1] == 1
    assert table("z", "", price)[-1][-1] == 2
    print(ncheck, "thresholds,", passed, "verified tracebacks;", dict(counts))

if __name__ == "__main__":
    main()
