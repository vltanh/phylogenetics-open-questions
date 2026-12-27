"""Direct character-wise tests of the leaf rankings and coverage on synthetic alignments."""

from fractions import Fraction as Q
from itertools import combinations
from random import Random

from verify import balanced_groups, fasta, miss_all, run_initial, short_sample, walsh


def direct_distances(rows, width):
    seqs = fasta(rows, width).splitlines()[1::2]
    return [[sum(x != y for x, y in zip(a, b, strict=True)) for b in seqs] for a in seqs]


def cover_oracle(dist, m, multiplier, priority):
    n = len(dist)
    out = [sum(row) for row in dist]
    scores = {(i, j): (n - 2) * dist[i][j] - out[i] - out[j]
              for i in range(n) for j in range(n)}
    ranks = [sorted(range(n), key=lambda j: (scores[i, j], j)) for i in range(n)]
    seeds = []
    transferred = {}
    assigned = set()
    for i in priority:
        if i in assigned:
            continue
        seeds.append(i)
        eligible = [j for j in ranks[i] if j != i][:m]
        gate = multiplier * dist[i][ranks[i][2 * m - 1]]
        assigned.add(i)
        for j in eligible:
            if j in assigned or dist[i][j] > gate:
                continue
            # Selection uses the recipient's criterion only within the supplied prefix.
            pool = sorted((k for k in ranks[i][:2 * m] if k != j),
                          key=lambda k: (scores[j, k], k))
            transferred[j] = pool[:m]
            assigned.add(j)
    return seeds, transferred, ranks, out


def verify_case(fixture, m, multiplier, shuffled=False):
    rows, width = fixture
    dist = direct_distances(rows, width)
    priority = list(range(len(rows)))
    if shuffled:
        Random(len(rows)).shuffle(priority)
    else:
        priority.sort(key=lambda i: sum(dist[i]))
    seeds, inherited, ranks, out = cover_oracle(dist, m, multiplier, priority)
    full, parent, lists = run_initial(rows, m, multiplier, priority)
    assert full == seeds
    assert set(parent) == set(inherited)
    assert all(lists[j] == hits for j, hits in inherited.items())
    assert len(full) + len(parent) == len(rows)
    return dist, seeds, inherited, ranks, out


def check():
    for k in (4, 5):
        dist, seeds, inherited, _, _ = verify_case(walsh(k), round((2**k)**0.5), Q(31, 32), True)
        assert all(dist[i][j] == 2**(k - 1) for i, j in combinations(range(2**k), 2))
        assert len(seeds) == 2**k and not inherited
    for m in (4, 5, 8):
        _, seeds, inherited, ranks, out = verify_case(miss_all(m), m, Q(3, 4))
        assert seeds[0] == 0 and out[0] < min(out[1:])
        assert set(ranks[1]) == set(range(m * m))
        true_hits = [i for i in ranks[1] if i != 1][:m]
        assert set(true_hits) == set(range(2, m + 2))
        assert len(inherited[1]) == m and set(inherited[1]).isdisjoint(true_hits)
        _, seeds, inherited, _, _ = verify_case(balanced_groups(m), m, Q(3, 4), True)
        assert len(seeds) == m and len(inherited) == m * m
    dist, seeds, inherited, _, _ = verify_case(short_sample(17, Q(3, 4)), 4, Q(3, 4), True)
    off = [dist[i][j] for i, j in combinations(range(17), 2)]
    assert min(off) > Q(3, 4) * max(off) and len(seeds) == 17 and not inherited
    print("Direct Hamming ranks, directed coverage, and accepted zero-recall transfers agree.")


if __name__ == "__main__":
    check()
