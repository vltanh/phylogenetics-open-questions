"""Exact initial top-hit checks and optional replay against two upstream binaries."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from math import ceil, log, log2
from pathlib import Path
from random import Random
import re
import subprocess


def walsh(k):
    n = 1 << k
    return [sum(((i & j).bit_count() % 2) << j for j in range(n)) for i in range(n)], n


def from_cuts(n, cuts):
    rows = [0] * n
    position = 0
    for side, length in cuts:
        bits = ((1 << length) - 1) << position
        for i in side:
            rows[i] |= bits
        position += length
    return rows, position


def miss_all(m):
    n = m * m
    q = n - m - 2
    cluster = range(2, m + 2)
    other = range(m + 2, n)
    cuts = [(range(1, m + 2), q - 1), (cluster, q - 1), (other, m + 1)]
    cuts.extend(([i], 4 * q if i in other else 1) for i in range(n))
    return from_cuts(n, cuts)


def balanced_groups(m):
    n = m * (m + 1)
    groups = [range(i * (m + 1), (i + 1) * (m + 1)) for i in range(m)]
    return from_cuts(n, [(g, 4) for g in groups] + [([i], 1) for i in range(n)])


def compute(rows):
    distances = [[(x ^ y).bit_count() for y in rows] for x in rows]
    out = [sum(row) for row in distances]
    n = len(rows)
    q = [[(n - 2) * distances[i][j] - out[i] - out[j] for j in range(n)] for i in range(n)]
    ranking = [sorted(range(n), key=lambda j: q[i][j]) for i in range(n)]
    return distances, out, ranking, q


def run_initial(rows, m, alpha, order=None, later=False):
    distances, out, ranking, _ = compute(rows)
    if order is None:
        order = sorted(range(len(rows)), key=lambda i: out[i])
    full, parent, lists = [], {}, {}
    for seed in order:
        if seed in lists:
            continue
        full.append(seed)
        prefix = ranking[seed][:2 * m]
        all_other = [i for i in ranking[seed] if i != seed]
        lists[seed] = all_other[:m]
        tested = ranking[seed][:m] if later else lists[seed]
        cutoff = alpha * distances[seed][prefix[-1]]
        for i in tested:
            if i not in lists and distances[seed][i] <= cutoff:
                eligible = set(prefix) - {i}
                lists[i] = [j for j in ranking[i] if j in eligible][:m]
                parent[i] = seed
    return full, parent, lists


def check_counterexamples():
    for k in range(4, 9):
        rows, width = walsh(k)
        n = len(rows)
        m = round(n**0.5)
        assert len(set(rows)) == n
        assert all((x ^ y).bit_count() * 2 == width for x, y in combinations(rows, 2))
        for alpha in (Fraction(3, 4), Fraction(999, 1000), log2(n) / (log2(n) + 2)):
            for order in (range(n), reversed(range(n))):
                full, parent, _ = run_initial(rows, m, alpha, order)
                assert len(full) == n and not parent
                assert len(full) * n * width == n * n * width


def check_ranked_transfer():
    for m in range(4, 11):
        rows, _ = miss_all(m)
        _, out, ranking, score = compute(rows)
        n = len(rows)
        assert len(set(rows)) == n
        assert out[0] < min(out[1:])
        assert score[0][1] < min(score[0][m + 2:])
        assert max(score[0][m + 2:]) < min(score[0][2:m + 2])
        actual = set(range(2, m + 2))
        assert set([i for i in ranking[1] if i != 1][:m]) == actual
        for later in (False, True):
            full, parent, lists = run_initial(rows, m, Fraction(3, 4), later=later)
            assert full[0] == 0 and parent[1] == 0
            assert len(lists[1]) == m and actual.isdisjoint(lists[1])


def check_grouped():
    for m in range(4, 11):
        rows, _ = balanced_groups(m)
        order = list(range(len(rows)))
        Random(m).shuffle(order)
        full, parent, _ = run_initial(rows, m, Fraction(3, 4), order)
        assert len(full) == m and len(parent) == len(rows) - m


def short_sample(n, alpha):
    slack = (1 - alpha) / 8
    width = ceil(log(n) / slack**2)
    random = Random(n)
    return [random.getrandbits(width) for _ in range(n)], width


def check_short():
    for n in (17, 36, 100):
        for alpha in (0.75, log2(n) / (log2(n) + 2)):
            rows, width = short_sample(n, alpha)
            distances = [(x ^ y).bit_count() / width for x, y in combinations(rows, 2)]
            assert min(distances) > alpha * max(distances)
            assert min(distances) > 0.3
            full, parent, _ = run_initial(rows, round(n**0.5), alpha)
            assert len(full) == n and not parent


def fasta(rows, width):
    alphabet = str.maketrans("01", "AC")
    return "".join(f">seq{i}\n{format(row, f'0{width}b').translate(alphabet)}\n" for i, row in enumerate(rows))


def upstream(binary, later):
    args = [str(binary.resolve()), "-nt", "-verbose", "3", "-nni", "0"]
    if later:
        args.extend(["-noml", "-nosupport"])
    else:
        args.extend(["-boot", "1"])
    for n_exp in (4, 5, 6):
        rows, width = walsh(n_exp)
        run = subprocess.run(args, input=fasta(rows, width), text=True, capture_output=True, check=True)
        seeds = re.findall(r"^Trying seed (\d+)", run.stderr, re.MULTILINE)
        assert sorted(map(int, seeds)) == list(range(len(rows)))
        assert "Near neighbor" not in run.stderr
    for m in (4, 5, 6):
        rows, width = miss_all(m)
        run = subprocess.run(args, input=fasta(rows, width), text=True, capture_output=True, check=True)
        regions = re.split(r"^Trying seed ", run.stderr, flags=re.MULTILINE)
        assert regions[1].startswith("0\n")
        assert re.search(r"^Near neighbor 1 ", regions[1], re.MULTILINE)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--fasttree-v1", type=Path)
    parser.add_argument("--fasttree-v22", type=Path)
    args = parser.parse_args()
    check_counterexamples()
    check_short()
    check_grouped()
    check_ranked_transfer()
    print("Exact checks passed for 5 Walsh sizes, 6 short samples, 7 grouped cases and 7 zero-recall sizes")
    if args.fasttree_v1:
        upstream(args.fasttree_v1, later=False)
        print("FastTree 1.0.0 reproduced the full scans and the accepted transfers")
    if args.fasttree_v22:
        upstream(args.fasttree_v22, later=True)
        print("FastTree 2.2.0 reproduced the full scans and the accepted transfers")
