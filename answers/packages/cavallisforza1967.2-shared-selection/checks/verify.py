"""Check the clock covariance reconstruction and quartet equations exactly."""

import itertools
import json
from fractions import Fraction
from functools import cache
from pathlib import Path


@cache
def trees(tips):
    if len(tips) == 1:
        return (tips[0],)
    result = []
    for size in range(len(tips) - 1):
        for chosen in itertools.combinations(tips[1:], size):
            left = (tips[0], *chosen)
            right = tuple(tip for tip in tips if tip not in left)
            result.extend(itertools.product(trees(left), trees(right)))
    return tuple(result)


def clade_depths(tree, depth, height):
    if isinstance(tree, int):
        return {frozenset((tree,)): height}
    left, right = tree
    descendants = clade_depths(left, depth + 1, height)
    descendants.update(clade_depths(right, depth + 1, height))
    descendants[frozenset.union(*descendants)] = depth
    return descendants


def covariance(depths, n):
    return tuple(tuple(max(value for clade, value in depths.items()
                           if i in clade and j in clade) for j in range(n))
                 for i in range(n))


def environmental(profiles, strengths):
    return tuple(tuple(sum(a * v[i] * v[j]
                           for a, v in zip(strengths, profiles, strict=True))
                       for j in range(len(profiles[0])))
                 for i in range(len(profiles[0])))


def combine(first, second, sign=1):
    n = len(first)
    return tuple(tuple(first[i][j] + sign * second[i][j] for j in range(n))
                 for i in range(n))


def reconstruct_depths(matrix):
    """Recover clades using threshold partitions and their merge depths."""
    n = len(matrix)
    heights = sorted({matrix[i][j] for j in range(n) for i in range(j + 1)})
    result = {}
    for threshold in heights:
        pending = set(range(n))
        while pending:
            seed = min(pending)
            block = frozenset(j for j in range(n) if matrix[seed][j] >= threshold)
            assert block <= pending
            assert all(matrix[i][j] >= threshold for i in block for j in block)
            result[block] = threshold
            pending.difference_update(block)
    return result


def recover_single(observed, profile):
    n = len(profile)
    exposed = next((i for i in range(1, n) if profile[i] != profile[0]), None)
    if exposed is None:
        offset = min(observed[i][j] for i in range(n) for j in range(i))
        return tuple(tuple(value - offset for value in row) for row in observed)
    numerator = observed[exposed][exposed] - observed[0][0]
    denominator = profile[exposed] ** 2 - profile[0] ** 2
    intensity = Fraction(numerator, denominator)
    return combine(observed, environmental((profile,), (intensity,)), -1)



def verify_mixed_exposures():
    depths = {frozenset(range(4)): Fraction(0), frozenset((0, 1)): Fraction(1, 3),
              frozenset((2, 3)): Fraction(2, 7)}
    depths.update((frozenset((tip,)), Fraction(5, 3)) for tip in range(4))
    edge_lengths = {}
    for clade, depth in depths.items():
        parents = [larger for larger in depths if clade < larger]
        if parents:
            parent = min(parents, key=len)
            edge_lengths[clade] = depth - depths[parent]
    incidence_covariance = tuple(tuple(sum(length for clade, length in edge_lengths.items()
                                             if i in clade and j in clade)
                                        for j in range(4)) for i in range(4))
    assert incidence_covariance == covariance(depths, 4)

    common = (1, 1, 1, 1)
    first, second = (0, 1, 0, 0), (0, 0, 2, 0)
    strengths = (Fraction(3, 8), Fraction(2, 5), Fraction(1, 9))
    observed = combine(incidence_covariance, environmental((common, first, second), strengths))
    residual = combine(observed, environmental((first, second),
        (observed[1][1] - observed[0][0], (observed[2][2] - observed[0][0]) / 4)), -1)
    root_offset = min(residual[i][j] for i in range(4) for j in range(i))
    recovered = tuple(tuple(value - root_offset for value in row) for row in residual)
    assert recovered == incidence_covariance
    assert reconstruct_depths(recovered) == depths


def check():
    verify_mixed_exposures()
    counts = {}
    models = 0
    for n in range(2, 7):
        topologies = trees(tuple(range(n)))
        counts[n] = len(topologies)
        for tree in topologies:
            depths = clade_depths(tree, 0, n + 1)
            matrix = covariance(depths, n)
            assert reconstruct_depths(matrix) == depths
            for profile in ((0,) * n, (2,) * n, tuple(range(n)),
                            tuple(i % 2 for i in range(n))):
                for intensity in (0, Fraction(4, 7), 5):
                    observed = combine(matrix, environmental((profile,), (intensity,)))
                    assert recover_single(observed, profile) == matrix
                    models += 1
    assert list(counts.values()) == [1, 3, 15, 105, 945]

    first_tree = ((0, 1), (2, 3))
    second_tree = ((0, 2), (1, 3))
    four_profiles = ((1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 0), (0, 1, 0, 1))
    quartet_checks = 0
    for internal, pendant, strength in itertools.product(
            (Fraction(1, 4), 1, 3), (Fraction(1, 3), 1, 7), (Fraction(1, 11), 2)):
        height = internal + pendant
        left = {clade: depth if depth != 1 else internal
                for clade, depth in clade_depths(first_tree, 0, height).items()
                if len(clade) > 1}
        right = {clade: depth if depth != 1 else internal
                 for clade, depth in clade_depths(second_tree, 0, height).items()
                 if len(clade) > 1}
        for i in range(4):
            left[frozenset((i,))] = right[frozenset((i,))] = height
        left_tree = covariance(left, 4)
        right_tree = covariance(right, 4)
        assert left_tree != right_tree
        low, high = strength, strength + internal
        first = combine(left_tree, environmental(four_profiles, (low, low, high, high)))
        second = combine(right_tree, environmental(four_profiles, (high, high, low, low)))
        assert first == second
        quartet_checks += 1

    return {"rooted_clock_trees_by_tip_count": counts,
            "exact_single_exposure_checks": models,
            "positive_length_and_variance_quartet_checks": quartet_checks}


if __name__ == "__main__":
    result = check()
    expected = json.loads(Path(__file__).with_name("results.json").read_text())
    assert json.loads(json.dumps(result)) == expected
    print(json.dumps(result, indent=2))
