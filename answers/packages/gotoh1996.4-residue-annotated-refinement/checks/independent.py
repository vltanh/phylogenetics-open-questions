"""Check the range tree and exhaustive projected pair scores by independent constructions."""

from fractions import Fraction
from itertools import combinations, groupby, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from refinement import PairTerms, RangeMaximum, merge, realign, refine


def merged_rows(profile, query):
    """Enumerate the placements of occupied profile and query columns independently."""
    n = len(profile[0]) if profile else 0
    m = len(query)
    for length in range(max(n, m), n + m + 1):
        columns = set(range(length))
        for profile_slots in combinations(range(length), n):
            for query_slots in combinations(range(length), m):
                if set(profile_slots) | set(query_slots) != columns:
                    continue
                result = []
                for row, slots in [(row, profile_slots) for row in profile] + [(query, query_slots)]:
                    placement = dict(zip(slots, row, strict=True))
                    result.append("".join(placement.get(i, "-") for i in range(length)))
                yield result


def grouped_score(a, b, terms):
    projected = []
    x = y = 0
    for left, right in zip(a, b, strict=True):
        p, q = left != "-", right != "-"
        x += p
        y += q
        if p or q:
            projected.append(((p, q), x, y))
    gain = 0
    for kind, run in groupby(projected, key=lambda item: item[0]):
        if kind == (True, True):
            gain += sum(terms.match(x, y) for _, x, y in run)
        else:
            cost = terms.profile_only if kind[0] else terms.query_only
            _, x, y = next(run)
            opening, extension = cost(x, y)
            gain -= opening + extension
            gain -= sum(cost(x, y)[1] for _, x, y in run)
    return terms.weight * gain


def check_tree():
    rng = Random(5007)
    for length in range(1, 18):
        active = {}
        tree = RangeMaximum(length)
        for _ in range(120):
            if rng.randrange(2):
                i = rng.randrange(length)
                value = Fraction(rng.randrange(-20, 21), rng.randrange(1, 10))
                active[i] = value
                tree.install(i, value)
            else:
                low, high = sorted(rng.choices(range(length), k=2))
                value = Fraction(rng.randrange(-20, 21), rng.randrange(1, 10))
                tree.add(low, high, value)
                for i in active:
                    if low <= i <= high:
                        active[i] += value
            assert tree.maximum == max(((value, i) for i, value in active.items()), default=None)


def check_alignments():
    terms = [
        PairTerms(lambda p, q: Fraction(3*p - q, 2),
                  lambda p, q: (2+p*q, Fraction(p+q, 3)),
                  lambda p, q: (q+p, Fraction(p+2*q, 4)), Fraction(7, 3)),
        PairTerms(lambda p, q: 1-2*p+q,
                  lambda p, q: (q*q+p, p), lambda p, q: (p*p+q, q), Fraction(1, 7)),
    ]
    for length in range(5):
        for columns in product((("A", "-"), ("-", "B"), ("C", "D")), repeat=length):
            profile = ["".join(col[i] for col in columns) for i in range(2)]
            for query in ("", "X", "XY", "XYZ"):
                score, path = realign(profile, query, terms)
                expected = max(sum(grouped_score(candidate[i], candidate[-1], terms[i])
                                   for i in range(2))
                               for candidate in merged_rows(profile, query))
                result = merge(profile, query, path)
                assert sum(grouped_score(result[i], result[-1], terms[i]) for i in range(2)) == score == expected
    models = {(0, 1): terms[0], (0, 2): terms[1], (1, 2): terms[0].reversed()}
    initial = ("A-BC", "-XY-", "D-Z-")
    fixed = refine(initial, models)
    total = lambda a: sum(grouped_score(a[i], a[j], term) for (i, j), term in models.items())
    assert total(initial) <= total(fixed)
    for query_index in range(3):
        other = [i for i in range(3) if i != query_index]
        col = [(fixed[other[0]][j], fixed[other[1]][j]) for j in range(len(fixed[0]))]
        profile = ["".join(c[i] for c in col if c != ("-", "-")) for i in range(2)]
        for a in merged_rows(profile, fixed[query_index].replace("-", "")):
            restored = a[:-1]
            restored.insert(query_index, a[-1])
            assert total(restored) <= total(fixed)

    for invalid in ("", "S", "PP", "DQQ"):
        try:
            merge(["A"], "B", invalid)
        except ValueError:
            pass
        else:
            raise AssertionError("merge accepted an invalid path")


if __name__ == "__main__":
    check_tree()
    check_alignments()
    print("Independent range-tree, column-placement and pair-run checks passed")
