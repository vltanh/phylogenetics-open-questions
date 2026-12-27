"""Compare the banded search and midpoint constructions with an independent full-grid test."""

from itertools import combinations, product
from math import comb

from center import candidates, distance_within, find_center


def words(alphabet, limit):
    return ["".join(letters) for n in range(limit + 1) for letters in product(alphabet, repeat=n)]


def reference_distance(x, y):
    table = [[i + j for j in range(len(y) + 1)] for i in range(len(x) + 1)]
    for i, a in enumerate(x, 1):
        for j, b in enumerate(y, 1):
            table[i][j] = min(table[i - 1][j] + 1, table[i][j - 1] + 1,
                              table[i - 1][j - 1] + (a != b))
    return table[-1][-1]


def check_search():
    anchors = words("01", 4)
    pool = words("01", 6)
    lookup = {(x, z): reference_distance(x, z) for x in anchors for z in pool}
    checks = 0
    exact = 0
    for x, y in combinations(anchors, 2):
        for radius in range(3):
            expected = {z for z in pool if lookup[x, z] <= radius and lookup[y, z] <= radius}
            actual = set(candidates(x, y, radius, "01"))
            assert expected <= actual, (x, y, radius, expected - actual)
            if lookup[x, y] == 2 * radius:
                assert actual == expected, (x, y, radius, actual ^ expected)
                exact += 1
            for z in pool:
                assert distance_within(x, z, radius) == (lookup[x, z] <= radius), (x, z, radius)
            checks += 1
    triples = 0
    for instance in combinations(words("01", 3), 3):
        for radius in range(3):
            answer_exists = any(all(lookup[x, z] <= radius for x in instance) for z in pool)
            for first, second in ((0, 1), (0, 2), (1, 2)):
                found = find_center(instance, radius, "01", (first, second))
                assert (found is not None) == answer_exists, (instance, radius, first, second)
                assert found is None or all(lookup[x, found] <= radius for x in instance)
                triples += 1
    print(f"{checks} pair/radius cases ({exact} tight), {triples} triple/radius/pair cases")


def marked_word(n, picked):
    return "".join("1" if j in picked else "01" for j in range(n))


def check_examples():
    total = 0
    for n in range(8):
        for d in range(n + 1):
            left, right = "01" * n, "01" * (n - d)
            assert reference_distance(left, right) == 2 * d
            marked = {marked_word(n, picked) for picked in combinations(range(n), d)}
            assert len(marked) == comb(n, d)
            for middle in marked:
                assert reference_distance(left, middle) == reference_distance(middle, right) == d
                total += 1
    for n in range(7):
        for d in range(n + 1):
            separator = "#" * (4 * d + 1)
            left = "01" * n + separator + "01" * (n - d)
            right = "01" * (n - d) + separator + "01" * n
            assert len(left) == len(right) and reference_distance(left, right) == 4 * d
            marked = {marked_word(n, picked) for picked in combinations(range(n), d)}
            middle_words = {a + separator + b for a in marked for b in marked}
            assert len(middle_words) == comb(n, d) ** 2
            for middle in middle_words:
                assert reference_distance(left, middle) == reference_distance(middle, right) == 2 * d
                total += 1
    print(f"{total} explicitly constructed binary and ternary midpoints")


if __name__ == "__main__":
    check_search()
    check_examples()
