from itertools import combinations
from fractions import Fraction
import json

def ordered_partitions(n):
    if n == 0:
        yield ()
        return
    for p in ordered_partitions(n - 1):
        for j in range(len(p)):
            yield p[:j] + (p[j] + (n - 1,),) + p[j + 1:]
        for j in range(len(p) + 1):
            yield p[:j] + ((n - 1,),) + p[j:]

def permitted(partition, p, q, k):
    # Literal removal: discard <=k row labels, then erase empty columns.
    for size in range(k + 1):
        for removed in combinations(range(p + q), size):
            deleted = set(removed)
            residual = tuple(tuple(x for x in c if x not in deleted) for c in partition)
            residual = tuple(c for c in residual if c)
            expected = (tuple(x for x in range(p) if x not in deleted),
                        tuple(x for x in range(p, p + q) if x not in deleted))
            expected = tuple(c for c in expected if c)
            if tuple(tuple(sorted(c)) for c in residual) == expected:
                return True
    return False

def pair_counts(partition, p, q):
    # Sum all unordered row pairs with 0 for gaps, 1 for A and 2 for B.
    cells = [[0] * len(partition) for _ in range(p + q)]
    for j, col in enumerate(partition):
        for row in col:
            cells[row][j] = 1 if row < p else 2
    mismatch = gap = 0
    for i, j in combinations(range(p + q), 2):
        for a, b in zip(cells[i], cells[j]):
            if a == b:
                continue
            if a and b:
                mismatch += 1
            else:
                gap += 1
    return mismatch, gap

parameters = [(0, 0), (0, -1), (1, Fraction(-1, 3)), (1, 1), (1, 2), (2, 1), (3, 2), (Fraction(3, 2), Fraction(1, 3))]
counts = dict(alignments=0, neighborhood_decisions=0, exact_optima=0)
for total in range(2, 7):
    for p in range(1, total // 2 + 1):
        q = total - p
        best = {(k, g, d): None for k in range(p + 1) for g, d in parameters}
        for part in ordered_partitions(total):
            counts['alignments'] += 1
            mismatches, gaps = pair_counts(part, p, q)
            for k in range(p + 1):
                ok = permitted(part, p, q, k)
                counts['neighborhood_decisions'] += 1
                if ok:
                    for g, d in parameters:
                        val = d * mismatches + g * gaps
                        key = k, g, d
                        if best[key] is None or val < best[key]:
                            best[key] = val
        for (k, g, d), observed in best.items():
            threshold = 2 * g * p - (2 * g - d) * q
            predicted = 2 * g * p * q + min(0, k * (threshold - 2 * g * k))
            assert observed == predicted, (p, q, k, g, d, observed, predicted)
            counts['exact_optima'] += 1
print(json.dumps(counts, sort_keys=True))
