"""Small independent check from compatible split systems, including shared splits."""
from itertools import combinations, combinations_with_replacement


def compatible(left, right):
    overlap = left & right
    return not overlap or overlap in (left, right)


def audit(n):
    # Orient splits away from leaf n-1 and use maximal compatible families.
    cuts = [m for m in range(1 << (n - 1)) if 2 <= m.bit_count() <= n - 2]
    trees = [frozenset(parts) for parts in combinations(cuts, n - 3)
             if all(compatible(x, y) for x, y in combinations(parts, 2))]
    pairs = list(combinations(range(n), 2))
    crossing = {m: {p for p in pairs if (m >> p[0] ^ m >> p[1]) & 1} for m in cuts}
    scale = 1 << (n - 1)
    scores = []
    for tree in trees:
        weights = {p: scale >> (1 + sum(p in crossing[m] for m in tree)) for p in pairs}
        assert all(sum(w for p, w in weights.items() if i in p) == scale for i in range(n))
        scores.append({m: sum(weights[p] for p in crossing[m]) for m in cuts})

    checked = 0
    for i, start in enumerate(trees):
        neighbors = [j for j, other in enumerate(trees) if len(start - other) == 1]
        assert len(neighbors) == 2 * (n - 3)
        for truth in trees:
            if truth == start:
                continue
            def sufficient(moves):
                gains = [sum(scores[i][e] - scores[j][e] for j in moves) for e in truth]
                return min(gains) >= 0 and 6 * sum(gains) >= len(moves) * scale
            assert any(sufficient(moves) for k in range(1, 4)
                       for moves in combinations_with_replacement(neighbors, k))
            checked += 1
    print(f"{n} taxa, {len(trees)} labelled trees, {checked} certified ordered pairs")


if __name__ == "__main__":
    for leaves in (4, 5, 6):
        audit(leaves)
