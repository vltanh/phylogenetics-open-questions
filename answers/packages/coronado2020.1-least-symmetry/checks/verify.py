"""Independent exact shape enumeration and scalar-control checks."""
import sys
from pathlib import Path
from collections import Counter
from functools import cache
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from least_symmetry import Optimizer, spectra, minimum_colless, optimal_splits

@cache
def all_shapes(n):
    if n == 1:
        return ((),)
    out = set()
    for a in range(1, n//2 + 1):
        for x in all_shapes(a):
            for y in all_shapes(n-a):
                out.add(tuple(sorted((x, y))))
    return tuple(sorted(out))

@cache
def stats(tree):
    if not tree:
        return 1, 0, 0
    x, y = tree
    a, ca, sa = stats(x)
    b, cb, sb = stats(y)
    return a+b, ca+cb+abs(a-b), sa+sb+(x==y)

def main():
    dist = spectra(512)
    opt = Optimizer(8192)
    checked = 0
    for n in range(1, 17):
        raw = [stats(t) for t in all_shapes(n)]
        c = min(t[1] for t in raw)
        actual = Counter(t[2] for t in raw if t[1] == c)
        assert c == minimum_colless(n)
        assert actual == dist[n], (n, actual, dist[n])
        checked += len(raw)
    for n in range(1, 513):
        first = sorted(s for s, count in dist[n].items() for _ in range(min(count, 3)))[:3]
        assert opt.first_scores(n) == first, (n, first, opt.first_scores(n))
    for n in range(2, 2049):
        brute = {(a, n-a) for a in range(1,n//2+1)
                 if minimum_colless(a)+minimum_colless(n-a)+n-2*a == minimum_colless(n)}
        assert set(optimal_splits(n)) == brute
        assert len(optimal_splits(n)) == len(brute)
    for r in range(8):
        n = 48 * 2**r
        assert opt.minimum(n) == 29*2**r
        assert opt.first_scores(n) == [29*2**r]*3
        if n <= 512:
            assert dist[n][29*2**r] == 3
    # A real failure, not an artificial weighted-set counterexample.
    two = Optimizer(192, retain=2)
    assert two.minimum(192) == 117
    assert opt.minimum(192) == 116
    assert dist[24][14] == 1
    assert dist[48][29] == 3
    print(f'PASS: {checked} independently enumerated unordered shapes through 16 leaves; '
          '512 full spectra vs three-representative summaries; 2047 sparse split sets; '
          '8 infinite-ray instances; genuine two-representative failure at n=192.')
    print('First 3 scores at n=24,48,96,192:', [opt.first_scores(n) for n in (24,48,96,192)])

if __name__ == '__main__':
    main()
