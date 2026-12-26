"""Check raw bootstrap counts and the independent cache lower bound examples."""

from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from cache import DistanceCache, k2p


def direct_counts(left, right, sites):
    valid = transitions = transversions = 0
    for k in sites:
        x, y = left[k], right[k]
        if "-" in (x, y):
            continue
        valid += 1
        if x == y:
            continue
        if x + y in ("AG", "GA", "CT", "TC"):
            transitions += 1
        else:
            transversions += 1
    return valid, transitions, transversions


def counts_as_weights(sites, width):
    weights = [0] * width
    for k in sites:
        weights[k] += 1
    return weights


def reference_matrix(rows, indices):
    return {
        (i, j): direct_counts(rows[i], rows[j], indices)
        for i, j in combinations(range(len(rows)), 2)
    }


def check_cache():
    rng = Random(2008169)
    tested = 0
    succeeded = 0
    avoided = 0
    for width in range(1, 35):
        references = ["".join(rng.choices("AAACCGGT-", k=width)) for _ in range(7)]
        references += references[2:4]  # Distinct labels sharing one sequence.
        draws = [rng.choices(range(width), k=width) for _ in range(8)]
        cache = DistanceCache(references, [counts_as_weights(draw, width) for draw in draws])
        for _ in range(12):
            query = "".join(rng.choices("AAACCGGT-", k=width))
            selected = rng.sample(range(len(references)), rng.randrange(1, 10))
            rows = [references[i] for i in selected] + [query]
            expected = [reference_matrix(rows, indices) for indices in draws]
            for attempt, exact in enumerate(expected):
                assert cache.count_table(attempt, selected, query) == exact
                tested += 1
            minimum = rng.randrange(1, width + 1)
            first = next(((attempt, exact) for attempt, exact in enumerate(expected)
                          if all(s[0] >= minimum for s in exact.values())), None)
            assert cache.choose_attempt(range(len(draws)), selected, query, minimum) == first
            if first is None:
                avoided += 1
            else:
                succeeded += 1

    rows = ["A" * 24, "G" + "A" * 23, "AG" + "A" * 22]
    assert direct_counts(rows[0], rows[1], range(24)) == direct_counts(rows[0], rows[2], range(24))
    chosen = [0] + [i for i in range(24) if i != 1 and i != 0] + [2]
    assert len(chosen) == 24
    assert k2p(direct_counts(rows[0], rows[1], chosen)) > k2p(direct_counts(rows[0], rows[2], chosen))
    print(f"{tested} cached tables matched direct column resampling")
    print(f"{succeeded} first admissible attempts and {avoided} all-fail outcomes matched")


def fingerprint(bit_blocks, number_of_rows):
    pairs = list(combinations(range(number_of_rows), 2))
    rows = [[] for _ in range(number_of_rows)]
    block_lengths = []
    for bits in bit_blocks:
        before = len(rows[0])
        for (i, j), bit in zip(pairs, bits, strict=True):
            first = {i} if bit else {i, j}
            second = {j} if bit else set()
            for k, row in enumerate(rows):
                row += ["G" if k in first else "A", "G" if k in second else "A"]
        for row in rows:
            row.extend("A" * max(20, 6 * len(pairs)))
        block_lengths.append(len(rows[0]) - before)
    tables = []
    start = 0
    for part in block_lengths:
        sampled = list(range(start, start + part)) * len(block_lengths)
        assert len(sampled) == len(rows[0])
        tables.append(tuple(direct_counts(rows[i], rows[j], sampled) for i, j in pairs))
        start += part
    return tuple(tables)


def check_injective():
    trials = 0
    for n, b in ((2, 4), (3, 2), (4, 1)):
        m = n * (n - 1) // 2
        results = set()
        for bits in product((0, 1), repeat=m * b):
            blocks = [bits[k:k+m] for k in range(0, len(bits), m)]
            value = fingerprint(blocks, n)
            assert value not in results
            assert all(k2p(counts) != float("inf") for block in value for counts in block)
            results.add(value)
        assert len(results) == 2 ** (m * b)
        trials += len(results)
    print(f"{trials} fixed-schedule distance fingerprints were distinct within their families")


if __name__ == "__main__":
    check_cache()
    check_injective()
