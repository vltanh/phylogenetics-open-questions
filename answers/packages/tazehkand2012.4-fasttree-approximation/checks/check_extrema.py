"""Compare exact extrema to literal pair orders and exhaustive rooted tree scores."""
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import subprocess
import sys

from verify import ft, prefix_components, relation, trees


def small(n):
    taxa = tuple(range(n))
    pairs = list(combinations(taxa, 2))
    universe = [(x, y, z) for x, y in pairs for z in taxa if z not in (x, y)]
    possible = [relation(tree, n) for tree in trees(taxa)]
    outputs = {}
    for e in pairs:
        for f in pairs:
            if f == e:
                continue
            # The next successful union can only form the full cluster.
            clusters = prefix_components(n, [e, f])
            outputs[e, f] = {(x, y, z) for x, y, z in universe
                             if any(x in c and y in c and z not in c for c in clusters)}
            assert outputs[e, f] in possible
    full, unrestricted = Fraction(1), Fraction(1)
    for take in product((0, 1), repeat=len(universe)):
        R = {t for t, bit in zip(universe, take) if bit}
        if not R:
            continue
        score = {pair: 0 for pair in pairs}
        for x, y, z in R:
            for pair in combinations(sorted((x, y, z)), 2):
                score[pair] += 1 if pair == (x, y) else -1
        opt = max(len(R & T) for T in possible)
        best = max(score.values())
        alg = min(len(R & outputs[e, f]) for e in pairs if score[e] == best
                  for f in pairs if e != f and score[f] == max(score[g] for g in pairs if g != e))
        unrestricted = min(unrestricted, Fraction(alg, opt))
        if set().union(*R) == set(taxa):
            full = min(full, Fraction(alg, opt))
    return full, unrestricted


def cycles():
    for size in (5, 6, 7, 8, 11, 23):
        data, m = ft.orbit(size)
        taxa, requests = ft.validate(data)
        assert len(requests) == m*(size-m)
        if m == 5:
            assert len({frozenset(t) for t in requests}) == len(requests)
        opt = (2 if m == 4 else 4)*(size-m)
        witness = ft.orbit_witness(m, size)
        assert len(set(requests) & relation(witness, size)) == opt
        if size <= 7:
            assert opt == max(len(set(requests) & relation(t, size)) for t in trees(tuple(range(size))))
        for seed in range(8):
            out, tree, scores = ft.run(data, seed, bool(seed % 2), core=m)
            assert not out["displayed_input_triplets"] and not (relation(tree, size) & set(requests))
            assert all(scores[i, j] == -(size-m)*(int((i+2) % m == j) + int((j+2) % m == i))
                       if j < m else scores[i, j] == 0 for i, j in scores)
            assert all(u.startswith("c") and v.startswith("c") for u, v, _ in out["merges"][:m-1])
        result = subprocess.check_output([sys.executable, "-B", str(Path(ft.__file__)), "--zero", str(size)])
        out = json.loads(result)
        assert out["optimum"] == opt and out["displayed_input_triplets"] == 0
    data = {"taxa": list("abcd"), "triplets": [list("bdc"), list("cdb")]}
    assert any(ft.run(data, seed, allow_unused=True)[0]["displayed_input_triplets"] == 0
               for seed in range(100))


if __name__ == "__main__":
    assert small(3) == (1, 1)
    assert small(4) == (Fraction(1, 3), 0)
    cycles()
    print("Sharp extrema agree with all small input sets, legal prefixes and orbit witnesses.")
