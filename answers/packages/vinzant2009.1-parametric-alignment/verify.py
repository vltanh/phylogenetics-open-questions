"""Exact checks for the DNA example and its four-row extension (Python 3)."""
from collections import Counter
from itertools import combinations, product


def words(blocks, width):
    top = "".join(u + "G" * b + "T" * width for u, b in blocks)
    bottom = "".join("G" * b + u + "T" * width for u, b in blocks)
    return top, bottom


def wlcs(x, y, weights):
    row = [0] * (len(y) + 1)
    for a in x:
        previous, row = row, [0]
        for j, b in enumerate(y, 1):
            score = max(previous[j], row[-1])
            if a == b:
                score = max(score, previous[j - 1] + weights[a])
            row.append(score)
    return row[-1]


def optimal_summaries(x, y, w):
    """Propagate all distinct summaries attaining the fixed-weight DP optimum."""
    zero = frozenset({(0, 0, 0)})
    row = [(0, zero)] * (len(y) + 1)
    for a in x:
        previous, row = row, [(0, zero)]
        for j, b in enumerate(y, 1):
            choices = [previous[j], row[-1]]
            if a == b:
                k = {"A": 0, "C": 1, "G": 2, "T": 2}[a]
                score, summaries = previous[j - 1]
                updated = {tuple(v[i] + (i == k) for i in range(3)) for v in summaries}
                choices.append((score + w[a], updated))
            best = max(score for score, _ in choices)
            row.append((best, frozenset().union(*(v for s, v in choices if s == best))))
    return row[-1]


def block_value(blocks, width, w):
    return sum(width * w["T"] + max(sum(w[a] for a in u), b * w["G"])
               for u, b in blocks)


def check_msa(blocks, width, top, bottom, w):
    # Normalize upper bounds by w["T"] exactly as in the manuscript.
    k, s = 4, w["T"]
    ratio = (max(w.values()) + s - 1) // s
    core = ratio * k
    tag_length = core + k - 1
    fence = ratio * (len(top) + tag_length) + 1
    rows = []
    aligned = []
    for i in range(k):
        forward = i < k // 2
        head = []
        for u, b in blocks:
            g = "G" * b
            if sum(w[a] for a in u) >= b * s:
                cols = ("-" * b + u + g, g + u + "-" * b)
            else:
                cols = (u + g + "-" * len(u), "-" * len(u) + g + u)
            head.append(cols[0 if forward else 1] + "T" * width)
        head.append("T" * fence)
        tag = "A" * i + "G" * core + "A" * (k - 1 - i)
        rows.append((top if forward else bottom) + "T" * fence + tag)
        head.append("A" * i + "-" * (k - 1 - i) + "G" * core
                    + "A" * (k - 1 - i) + "-" * i)
        aligned.append("".join(head))
    assert len(set(rows)) == k and all(Counter(r) == Counter(rows[0]) for r in rows)
    assert all(a.replace("-", "") == r for a, r in zip(aligned, rows))
    for i, j in combinations(range(k), 2):
        observed = sum(w[a] for a, b in zip(aligned[i], aligned[j]) if a == b != "-")
        assert observed == wlcs(rows[i], rows[j], w)


def main():
    blocks = [("A", 1), ("C", 1), ("AC", 3)]
    width = 3
    x, y = words(blocks, width)
    # Positive rational chamber interiors, written with a common denominator s.
    samples = [(1, 1, 2), (3, 1, 2), (6, 1, 2), (1, 3, 2),
               (1, 6, 2), (5, 5, 4), (2, 2, 1)]
    seen = set()
    for a, c, s in samples:
        w = {"A": a, "C": c, "G": s, "T": s}
        score, summaries = optimal_summaries(x, y, w)
        assert score == block_value(blocks, width, w) and len(summaries) == 1
        seen.update(summaries)
        check_msa(blocks, width, x, y, w)
    assert len(seen) == len(samples)
    cases = 0
    for blocks in product(product(["", "A", "C", "AC"], range(3)), repeat=2):
        x2, y2 = words(blocks, 2)
        for a, c, s in product((1, 3), repeat=3):
            w = {"A": a, "C": c, "G": s, "T": s}
            assert wlcs(x2, y2, w) == block_value(blocks, 2, w)
            cases += 1
    print(f"DNA example: length {len(x)}, {len(seen)} strict summaries.")
    print(f"Four-row witness: all six pair projections optimal in all {len(samples)} cells.")
    print(f"Additional guarded-word instances checked: {cases}.")


if __name__ == "__main__":
    main()
