"""Independent exhaustive-subset check of endpoint packing, no solver imports."""
from functools import lru_cache
from itertools import combinations
from random import Random


def audit(maps, weights, threshold):
    n = len(weights)
    pos = [{abs(v) - 1: i for i, v in enumerate(g)} for g in maps]
    signs = [{abs(v) - 1: 1 if v > 0 else -1 for v in g} for g in maps]

    def follows(a, b):
        return all(signs[g][a] == signs[g][b] and
                   signs[g][a] * (pos[g][b] - pos[g][a]) > 0
                   for g in range(len(maps)))

    def chain(xs):
        return all(follows(a, b) for a, b in zip(xs, xs[1:]))

    def split_retained(xs):
        if not xs:
            return []
        blocks = [[xs[0]]]
        for a, b in zip(xs, xs[1:]):
            adjacent = follows(a, b) and all(
                not any(min(pos[g][a], pos[g][b]) < pos[g][c] <
                        max(pos[g][a], pos[g][b]) for c in xs)
                for g in range(len(maps)))
            if adjacent:
                blocks[-1].append(b)
            else:
                blocks.append([b])
        return blocks

    best = 0
    candidates = {}
    for mask in range(1 << n):
        xs = [a for a in range(n) if mask >> a & 1]
        score = sum(weights[a] for a in xs)
        if all(sum(weights[a] for a in block) >= threshold
               for block in split_retained(xs)):
            best = max(best, score)
        if xs and chain(xs):
            key = (xs[0], xs[-1])
            old = candidates.get(key)
            if old is None or score > old[0]:
                candidates[key] = (score, xs)
    cand = [(key, score, xs) for key, (score, xs) in candidates.items()
            if score >= threshold]
    edges = [0] * len(cand)
    for i, j in combinations(range(len(cand)), 2):
        (a, b), _, _ = cand[i]
        (c, d), _, _ = cand[j]
        conflict = any(not (
            max(pos[g][a], pos[g][b]) < min(pos[g][c], pos[g][d]) or
            max(pos[g][c], pos[g][d]) < min(pos[g][a], pos[g][b]))
            for g in range(len(maps)))
        if conflict:
            edges[i] |= 1 << j
            edges[j] |= 1 << i

    @lru_cache(None)
    def packing(mask):
        if not mask:
            return 0
        available = [i for i in range(len(cand)) if mask >> i & 1]
        v = max(available, key=lambda i: (edges[i] & mask).bit_count())
        rest = mask ^ (1 << v)
        return max(packing(rest), cand[v][1] + packing(rest & ~edges[v]))

    value = packing((1 << len(cand)) - 1)
    assert value == best, (maps, weights, threshold, best, value, cand)
    assert len(cand) <= n * (n + 1) // 2
    return len(cand)


def main():
    rng = Random(723491)
    cases = 0
    for n in range(1, 9):
        for d in range(1, 5):
            for trial in range(40):
                maps = [list(range(1, n + 1))]
                for _ in range(d - 1):
                    row = list(range(1, n + 1))
                    rng.shuffle(row)
                    maps.append([a * rng.choice((-1, 1)) for a in row])
                weights = [rng.randint(-3, 9) for _ in range(n)]
                for threshold in (0, 1, 4, 12):
                    audit(maps, weights, threshold)
                    cases += 1
    print(f"PASS: {cases} independent retained-subset/endpoint-packing comparisons")


if __name__ == '__main__':
    main()
