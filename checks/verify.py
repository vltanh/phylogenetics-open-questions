"""Independent full-grid distance oracle and prescribed projection checks."""
from functools import cache
from itertools import product
from random import Random
from refine import column_cost, refine, refine_slot, score, unit


def grid(words, spokes=None, price=unit):
    """Full-grid oracle with explicit allowed projected path edges."""
    n = len(words)
    allowed = []
    for spoke in spokes or []:
        p = q = 0
        edges = set()
        for a, b in spoke:
            step = (a is not None, b is not None)
            edges.add(((p, q), step))
            p, q = p + step[0], q + step[1]
        allowed.append(edges)

    @cache
    def dp(state):
        if all(p == len(s) for p, s in zip(state, words)):
            return 0, 1
        best, count = float("inf"), 0
        for step in product(*[(False, True) if p < len(s) else (False,)
                              for p, s in zip(state, words)]):
            if not any(step):
                continue
            if any((step[0] or step[i]) and
                   ((state[0], state[i]), (step[0], step[i])) not in mask
                   for i, mask in enumerate(allowed, 1)):
                continue
            col = tuple(s[p] if take else None for s, p, take in zip(words, state, step))
            latter, ways = dp(tuple(p + take for p, take in zip(state, step)))
            value = column_cost(col, price) + latter
            if value < best:
                best, count = value, ways
            elif value == best:
                count += ways
        return best, count

    return dp((0,) * n)


def project(cols, i):
    return [(col[0], col[i]) for col in cols if col[0] is not None or col[i] is not None]


def spoke_sample(center, rng):
    cols = []
    for p in range(len(center) + 1):
        if rng.randrange(3):
            cols.append((None, rng.choice("01")))
        if p < len(center):
            cols.append((center[p], rng.choice("01") if rng.randrange(2) else None))
    return cols


def main():
    rng = Random(51)
    words = ("", "0", "1", "00", "10")
    values = {None: 0, "0": 1, "1": 4}
    metric = lambda a, b: abs(values[a] - values[b])
    for batch in product(words, repeat=3):
        for price in [unit, metric]:
            assert score(refine_slot(batch, price), price) == grid(batch, price=price)[0]
    long_word = "0" * 1500
    assert len(refine_slot(["", long_word, long_word])) == len(long_word)
    for _ in range(60):
        center = rng.choice(["", "0", "01"])
        spokes = [spoke_sample(center, rng) for _ in range(3)]
        rows = [center] + ["".join(y for _, y in p if y is not None) for p in spokes]
        cols = refine(center, spokes, metric)
        assert all(project(cols, i) == p for i, p in enumerate(spokes, 1))
        assert score(cols, metric) == grid(rows, spokes, metric)[0]
    hard = 0
    for m in (1, 2):
        for batch in product(("0", "1", "01", "10"), repeat=m):
            c = "0#"
            rows = [c] + ["#"] * m + [c + w for w in batch]
            spokes = [[("0", None), ("#", "#")]] * m + [
                [("0", "0"), ("#", "#")] + [(None, a) for a in w] for w in batch]
            sums = [sum(grid([x, y])[0] for y in rows) for x in rows]
            assert sums[1] == sums[0] + 1 and min(sums[1:]) > sums[0]
            assert all(grid([c, y])[1] == 1 for y in rows[1:])
            val = grid(rows, spokes)[0]
            assert val == m * (m + 1) + (m + 1) * sum(map(len, batch)) + grid(batch)[0]
            assert score(refine(c, spokes)) == val
            hard += 1
    print(f"250 duplicate-slot comparisons, 60 prescribed-star oracles, {hard} reductions passed")


if __name__ == "__main__":
    main()
