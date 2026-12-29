"""Exact finite comparisons with the executable Lean solvers."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

from verify import blend, column_bound


def perfect(haplotypes):
    if not haplotypes:
        return True
    m = len(next(iter(haplotypes)))
    return all(len({(x[i], x[j]) for x in haplotypes}) < 4
               for i, j in combinations(range(m), 2))


def options(row):
    unknown = [i for i, value in enumerate(row) if value == 2]
    for digits in product((0, 1), repeat=max(len(unknown) - 1, 0)):
        x, y = list(row), list(row)
        for i, bit in zip(unknown, (0,) + digits):
            x[i], y[i] = bit, 1 - bit
        yield frozenset((tuple(x), tuple(y)))


def brute(rows):
    choices = [list(options(g)) for g in rows]
    ph, pp = float("inf"), None
    for phase in product(*choices):
        H = set().union(*phase)
        ph = min(ph, len(H))
        if (pp is None or len(H) < pp) and perfect(H):
            pp = len(H)
    return ph, pp


@lru_cache(maxsize=None)
def all_families(m):
    haps = list(product((0, 1), repeat=m))
    data = []
    for size in range(len(haps) + 1):
        for H in combinations(haps, size):
            data.append((size, perfect(H), {blend(a, b)
                         for a, b in combinations_with_replacement(H, 2)}))
    return data


def family_optimum(m, rows):
    wanted = set(rows)
    ph = None
    for size, ok, resolved in all_families(m):
        if wanted <= resolved:
            if ph is None:
                ph = size
            if ok:
                return ph, size
    return ph, None


def cases():
    for m in range(4):
        genotypes = list(product((0, 1, 2), repeat=m))
        for n in range((4 if m == 3 else len(genotypes)) + 1):
            for rows in combinations(genotypes, n):
                if m and column_bound(rows) > 2:
                    continue
                best = family_optimum(m, rows)
                assert best == brute(rows)
                yield m, rows, best, "exhaustive"
    rng = Random(12482008)
    for _ in range(550):
        m, n = rng.randint(3, 7), rng.randint(1, 9)
        cols = []
        for _ in range(m):
            col = [rng.randrange(2) for _ in range(n)]
            for k in rng.sample(range(n), rng.randrange(min(n, 2) + 1)):
                col[k] = 2
            cols.append(col)
        rows = tuple(dict.fromkeys(zip(*cols)))
        yield m, rows, brute(rows), "seeded"
    for text in ("2222 2200 0011", "222 220 001", "2220 2202 0000",
                 "222 220 001 000", "2222 2220 0000 1111", "20 22 01 02",
                 "22222 22220", "22000 02200 20200 00022 00020 00002"):
        rows = tuple(tuple(map(int, s)) for s in text.split())
        assert column_bound(rows) <= 2
        yield len(rows[0]), rows, brute(rows), "structured"
    for n in (3, 4, 5, 7, 9, 12, 17):
        rows = tuple(tuple(2 if j in {i, (i+1) % n, i+n} else 0
                           for j in range(2*n)) for i in range(n))
        # Each edge charges its own private endpoint and a cover vertex.
        pp = n + (n+1)//2
        if n <= 7:
            ph, exact = brute(rows)
            assert exact == pp
        else:
            ph = None
        yield 2*n, rows, (ph, pp), "cycle"


def encode(m, rows):
    return " ".join(map(str, [m] + [sum(v * 3**i for i, v in enumerate(g)) for g in rows]))


def decode(m, text):
    if not text:
        return set()
    values = list(map(int, text.split(",")))
    assert all(0 <= v < 2**m for v in values)
    H = {tuple((v >> i) & 1 for i in range(m)) for v in values}
    assert len(H) == len(values)
    return H


def check(m, rows, optimum, line):
    def covers(H):
        return set(rows) <= {blend(a, b) for a, b in combinations_with_replacement(H, 2)}

    ph, pp = optimum
    left, right = line.split("|")
    H = decode(m, left)
    assert covers(H)
    if ph is not None:
        if ph:
            assert 4*len(H) + 6 <= 10*ph, (rows, ph, H)
        else:
            assert H == set()
    assert (pp is None) == (right == "x"), (rows, optimum, line)
    if right != "x":
        P = decode(m, right)
        assert len(P) == pp and perfect(P) and covers(P), (rows, pp, P)


def run():
    lean = Path(__file__).resolve().parents[1] / "lean"
    sample = list(cases())
    with TemporaryDirectory(dir=lean / ".lake") as scratch:
        path = Path(scratch) / "sample"
        path.write_text("".join(encode(m, rows) + "\n" for m, rows, _, _ in sample))
        result = subprocess.run(["lake", "env", "lean", "--run", "scripts/RunGreedy.lean", path],
                                cwd=lean, check=True, text=True, stdout=subprocess.PIPE)
    stats = dict(infeasible=0)
    for (m, rows, optimum, kind), line in zip(sample, result.stdout.splitlines(), strict=True):
        check(m, rows, optimum, line)
        stats[kind] = stats.get(kind, 0) + 1
        stats["infeasible"] += optimum[1] is None
    if "--snapshot" in sys.argv:
        assert stats == json.loads(Path(__file__).with_name("results.json").read_text())
    print(json.dumps(stats, indent=2))


if __name__ == "__main__":
    run()
