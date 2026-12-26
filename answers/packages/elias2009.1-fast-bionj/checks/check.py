from ctypes import CDLL, POINTER, byref, c_double, c_int
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import random
import subprocess
import sys

from fast_bionj import bionj, splits


def binary_trees(n):
    if n == 3:
        yield [(0, -1), (1, -1), (2, -1)]
        return
    for old in binary_trees(n - 1):
        for i, (u, v) in enumerate(old):
            new = 2 - n
            yield old[:i] + old[i + 1:] + [(u, new), (v, new), (n - 1, new)]


def distances(edges, n):
    graph = {}
    for u, v, w in edges:
        graph.setdefault(u, []).append((v, w))
        graph.setdefault(v, []).append((u, w))
    matrix = [[Fraction(0)] * n for _ in range(n)]
    for a in range(n):
        stack = [(a, None, Fraction(0))]
        while stack:
            u, parent, value = stack.pop()
            if u in range(n):
                matrix[a][u] = value
            stack.extend((v, u, value + w) for v, w in graph[u] if v != parent)
    return matrix


def recovery():
    rng = random.Random(729451)
    verified = 0
    clipped = 0
    for n in range(4, 8):
        for tree in binary_trees(n):
            edges = [(a, b, Fraction(rng.randrange(1, 8), 50) if max(a, b) >= 0
                      else Fraction(rng.randrange(10, 22), 10)) for a, b in tree]
            model = distances(edges, n)
            expected = splits(edges, n)
            for clean in (True, False):
                d = [row[:] for row in model]
                if not clean:
                    for a, b in combinations(range(n), 2):
                        floor = max(-49, 1 - int(100 * model[a][b]))
                        perturbation = Fraction(rng.randint(floor, 49), 100)
                        d[a][b] = d[b][a] = model[a][b] + perturbation
                fast, trace, _ = bionj(d)
                ref, ref_trace, _ = bionj(d, False)
                assert splits(fast, n) == splits(ref, n) == expected
                assert trace == ref_trace
                clipped += sum(lam in (0, 1) for _, _, lam, _ in trace)
                verified += 1
    print(f"{verified:,} exact recovery instances with matching full-BioNJ traces, {clipped:,} clipped weights")


def disagreement():
    matrix = [
        [0, 23, 32, 26, 24, 24], [23, 0, 27, 26, 23, 32],
        [32, 27, 0, 34, 22, 30], [26, 26, 34, 0, 21, 38],
        [24, 23, 22, 21, 0, 36], [24, 32, 30, 38, 36, 0],
    ]
    d = [[Fraction(x) for x in row] for row in matrix]
    fast, f, _ = bionj(d)
    ref, r, _ = bionj(d, False)
    assert all(d[i][j] <= d[i][k] + d[k][j]
               for i in range(6) for j in range(6) for k in range(6))
    assert f[0] == r[0] == (0, 5, Fraction(127, 192), Fraction(-193))
    assert f[1][:2] == (3, 4) and r[1][:2] == (2, 4)
    assert (f[1][3], r[1][3]) == (Fraction(-46321, 384), Fraction(-46421, 384))
    assert splits(fast, 6) != splits(ref, 6)
    return d


def workload():
    rng = random.Random(472)
    n = 256
    d = [[0.0] * n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        d[i][j] = d[j][i] = rng.uniform(30.0, 50.0)
    _, _, fast_calls = bionj(d)
    _, _, full_calls = bionj(d, False)
    assert fast_calls <= 2 * n * n and fast_calls < full_calls
    print(f"{n} taxa, {fast_calls:,} restricted and {full_calls:,} full Q evaluations")


def native(source, workdir, fixture):
    """Compile the pinned APE source with an allocation-only compatibility shim."""
    source = Path(source).resolve()
    workdir = Path(workdir).resolve()
    workdir.mkdir(parents=True, exist_ok=True)
    digest = "479937d61689e79d84d47b9fee305b3b3375beb21209b907fe1abdb71f36fc73"
    if sha256(source.read_bytes()).hexdigest() != digest:
        raise ValueError("Native source does not match the APE 5.4-1 commit")
    (workdir / "me.h").write_text(
        "#include <stdlib.h>\n#define R_alloc(count, width) calloc((count), (width))\n")
    lib = workdir / "bionj.so"
    subprocess.run(["cc", "-O2", "-shared", "-fPIC", "-I", str(workdir), str(source),
                    "-o", str(lib)], check=True)
    fn = CDLL(str(lib)).C_bionj
    fn.argtypes = [POINTER(c_double), POINTER(c_int), POINTER(c_int),
                   POINTER(c_int), POINTER(c_double)]
    fn.restype = None
    fixtures = [fixture]
    for n in range(4, 8):
        for tree in list(binary_trees(n))[:12]:
            fixtures.append(distances([(a, b, Fraction((a - b)**2 % 31 + 3, 2))
                                      for a, b in tree], n))
    for d in fixtures:
        n = len(d)
        flat = (c_double * (n * (n - 1) // 2))(*(float(d[a][b]) for a, b in combinations(range(n), 2)))
        starts = (c_int * (2 * n - 3))()
        ends = (c_int * (2 * n - 3))()
        lengths = (c_double * (2 * n - 3))()
        fn(flat, byref(c_int(n)), starts, ends, lengths)
        observed = [(a - 1, b - 1, w) for a, b, w in zip(starts, ends, lengths)]
        ref, _, _ = bionj(d, False)
        assert splits(observed, n) == splits(ref, n)
        native_d, ref_d = distances(observed, n), distances(ref, n)
        assert max(abs(native_d[a][b] - ref_d[a][b]) for a, b in combinations(range(n), 2)) < 2e-4
    print(f"{len(fixtures)} native APE comparisons reproduced the full-BioNJ topology and distances")


if __name__ == "__main__":
    recovery()
    fixture = disagreement()
    workload()
    if len(sys.argv) > 1:
        native(sys.argv[1], sys.argv[2], fixture)
