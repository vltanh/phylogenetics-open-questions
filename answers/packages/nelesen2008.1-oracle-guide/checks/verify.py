"""Exact finite verification. Run with Python 3.10 or newer."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product

RAW = ("CCACC", "CCCCC", "CCACCA", "CCCCA")
PROJECTIONS = (
    ("CCCC", "CCCC", "--A-", "ACCC", "CCCC", "CCAA"),
    ("CCCC", "CCCC", "ACAC", "CCCC", "CCCA", "--A-"),
)
PATTERNS = ("CCCC", "ACCC", "CCAA")
LIMIT = 750000


def end_points(partner):
    return tuple((i, 4 if i in (0, partner) else 5) for i in range(4)) + ((4, 5),)


@lru_cache(maxsize=None)
def affine_cost(a, b, gap=0):
    """Twice the reported affine cost, with gap indicating the previous move."""
    if not a:
        return len(b) + (4 if b and gap != 2 else 0)
    if not b:
        return len(a) + (4 if a and gap != 1 else 0)
    return min(
        2 * (a[0] != b[0]) + affine_cost(a[1:], b[1:]),
        (1 if gap == 1 else 5) + affine_cost(a[1:], b, 1),
        (1 if gap == 2 else 5) + affine_cost(a, b[1:], 2),
    )


def alignment_checks():
    words = tuple("".join(w) for w in product("AC", repeat=5))
    for partner, expected, position, wanted in (
        (1, ("CCCCC", "CCCCA"), 2, (3, 3, 2, 3, 3, 3)),
        (2, ("CCACC", "CCCCC"), 5, (4, 4, 3, 3, 3, 2)),
    ):
        edges = end_points(partner)

        def score(x, y):
            states = RAW + (x, y)
            return sum(affine_cost(states[i], states[j]) for i, j in edges)

        # The proof forces both lengths to five at twice-cost at most nine.
        assert [(x, y) for x, y in product(words, repeat=2) if score(x, y) <= 9] == [expected]
        assert score(*expected) == 9
        assert score(RAW[1], RAW[1]) == 11
        deletion_scores = []
        for skip in range(6):
            leaves = RAW[:2] + (RAW[2][:skip] + RAW[2][skip + 1 :], RAW[3])
            deletion_scores.append(sum(
                min(sum(states[i] != states[j] for i, j in edges)
                    for states in (column + ancestry for ancestry in product("ACGT", repeat=2)))
                for column in zip(*leaves)
            ))
        assert tuple(deletion_scores) == wanted
        projected = list(zip(RAW[0], RAW[1], RAW[2][:position] + RAW[2][position + 1 :], RAW[3]))
        projected.insert(position, ("-", "-", RAW[2][position], "-"))
        assert tuple(map("".join, projected)) == PROJECTIONS[partner - 1]
        triple = (RAW[1], RAW[2], expected[2 - partner])
        projection = list(zip(triple[0], triple[1][:position] + triple[1][position + 1 :], triple[2]))
        projection.insert(position, ("-", triple[1][position], "-"))
        for i in range(3):
            for j in range(i + 1, 3):
                x, y = zip(*((col[i], col[j]) for col in projection if col[i] != "-" or col[j] != "-"))
                column_cost = sum(5 if "-" in (a, b) else 2 * (a != b) for a, b in zip(x, y))
                assert column_cost == affine_cost(triple[i], triple[j])
        consensus = "".join(Counter(col).most_common(1)[0][0] for col in projection).replace("-", "")
        assert consensus == expected[2 - partner]


def homologies(columns):
    counts = [0] * 4
    result = set()
    for pattern in columns:
        for i in range(4):
            if pattern[i] == "-":
                continue
            for j in range(i + 1, 4):
                if pattern[j] != "-":
                    result.add((i, counts[i], j, counts[j]))
        for i in range(4):
            counts[i] += pattern[i] != "-"
    return result


def corners(partner, pattern):
    """Scaled site probabilities at each of 32 vertices in binary order."""
    result = []
    for copied in product((False, True), repeat=5):
        components = list(range(6))
        for copy, (a, b) in zip(copied, end_points(partner)):
            if copy:
                left, right = components[a], components[b]
                components = [left if label == right else label for label in components]
        observations = {(components[i], letter) for i, letter in enumerate(pattern) if letter != "-"}
        count = len({k for k, _ in observations})
        result.append(4 ** (4 - count) if count == len(observations) else 0)
    return tuple(result)


def box_score(values):
    p0, p1, p2 = values
    return p0**3 * p1 * p2


def split_corners(corner_values, coordinate):
    """Children use twice the parent scale, including retained endpoints."""
    bit = 1 << (4 - coordinate)
    left = [0] * 32
    right = [0] * 32
    for i in range(32):
        if i & bit:
            continue
        j = i | bit
        left[i] = 2 * corner_values[i]
        right[j] = 2 * corner_values[j]
        left[j] = right[i] = corner_values[i] + corner_values[j]
    return tuple(left), tuple(right)


def cover_conflict(partner):
    stack = [(0, [corners(partner, pattern) for pattern in PATTERNS])]
    counts = Counter()
    largest = Fraction(0)
    while stack:
        depth, sites = stack.pop()
        upper = Fraction(box_score(map(max, sites)), 1 << (5 * depth))
        if upper < LIMIT:
            counts[depth] += 1
            largest = max(largest, upper)
            continue
        assert depth < 8, "certificate failed at maximum depth"
        children = zip(*(split_corners(values, depth % 5) for values in sites))
        stack.extend((depth + 1, child) for child in children)
    return counts, largest


def likelihood_checks():
    q = (Fraction(3, 4), *(Fraction(255, 256),) * 3, Fraction(3, 4))
    weights = [Fraction(1)]
    for value in q:
        weights = [w * p for w in weights for p in (1 - value, value)]
    fit = [sum(w * val for w, val in zip(weights, corners(1, pattern))) for pattern in PATTERNS]
    assert fit == [Fraction(351318983, 2**23), Fraction(1690913, 2**19), Fraction(54109981, 2**24)]
    assert box_score(fit) > LIMIT
    for partner in (2, 3):
        histogram, largest = cover_conflict(partner)
        assert histogram == {2: 1, 3: 3, 4: 4, 5: 2, 6: 1, 7: 4, 8: 4}
        assert largest == 702464
    # Relabeling by (d,b,a,c) sends the second projection's split and
    # singleton to those of the first. The missing site contributes 1/4.
    relabeled = ["".join(col[i] for i in (3, 1, 0, 2)) for col in PROJECTIONS[1]]
    assert Counter(col for col in relabeled if "-" not in col) == Counter(
        col for col in PROJECTIONS[0] if "-" not in col
    )


if __name__ == "__main__":
    alignment_checks()
    exact, changed = map(homologies, reversed(PROJECTIONS))
    assert len(exact) == 30 and len(exact - changed) == 9
    likelihood_checks()
    print("Verified 2,048 candidate labelings, both median updates, 9 lost pairs out of 30,")
    print("and two exact 19-box likelihood certificates.")
