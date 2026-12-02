"""Reproduce the degree-eight S3 fiber by exact exhaustive enumeration."""
from collections import Counter
from itertools import combinations_with_replacement, permutations
import json
from pathlib import Path

PERMUTATIONS = tuple(permutations(range(3)))
LABEL = {perm: i for i, perm in enumerate(PERMUTATIONS)}
PRODUCT = tuple(
    tuple(LABEL[tuple(g[h[i]] for i in range(3))] for h in PERMUTATIONS)
    for g in PERMUTATIONS
)
INPUT = (2, 2, 1, 1, 1, 1)
OUTPUT = (3, 0, 0, 0, 3, 2)
EXPECTED = (
    ((0, 0, 0), (0, 0, 0), (1, 2, 4), (1, 3, 5), (2, 5, 4), (3, 4, 0), (4, 1, 5), (5, 1, 4)),
    ((0, 4, 4), (0, 5, 5), (1, 1, 0), (1, 1, 0), (2, 2, 0), (3, 3, 4), (4, 0, 4), (5, 0, 5)),
)


def remove(counts, labels):
    used = Counter(labels)
    return tuple(count - used[label] for label, count in enumerate(counts))


def enumerate_fiber():
    depths = [0] * (len(INPUT) + 1)
    tables = []

    def extend(first, second_remaining, output_remaining, rows):
        depths[first] += 1
        if first == len(INPUT):
            assert not any(second_remaining) and not any(output_remaining)
            tables.append(rows)
            return
        for second in combinations_with_replacement(range(len(INPUT)), INPUT[first]):
            next_second = remove(second_remaining, second)
            if min(next_second) < 0:
                continue
            output = tuple(PRODUCT[first][label] for label in second)
            next_output = remove(output_remaining, output)
            if min(next_output) < 0:
                continue
            added = tuple((first, j, k) for j, k in zip(second, output, strict=True))
            extend(first + 1, next_second, next_output, rows + added)

    extend(0, INPUT, OUTPUT, ())
    return depths, tuple(tables)


def report():
    depths, tables = enumerate_fiber()
    assert tables == EXPECTED
    assert all(len(table) == 8 for table in tables)
    assert set(tables[0]).isdisjoint(tables[1])
    return {
        "permutations_lexicographic": PERMUTATIONS,
        "multiplication_table": PRODUCT,
        "first_margin": INPUT,
        "second_margin": INPUT,
        "output_margin": OUTPUT,
        "prefix_counts": depths,
        "fiber": tables,
        "indispensable_degree": 8,
    }


if __name__ == "__main__":
    data = json.dumps(report(), indent=2) + "\n"
    path = Path(__file__).with_name("results.json")
    if path.exists():
        assert path.read_text() == data
    else:
        path.write_text(data)
    print("Verified the two disjoint tables in the degree-eight S3 fiber.")
