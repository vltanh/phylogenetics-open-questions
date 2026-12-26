"""Check candidate witnesses and deficit endpoints on synthetic ordered graphs."""

from itertools import combinations
from random import Random

from verify import options, reduced, via_reduction


def alignment_scores(source, target):
    left = sorted({v for edge in source for v in edge})
    right = sorted({v for edge in target for v in edge})
    target = set(target)
    for size in range(min(len(left), len(right)) + 1):
        for first in combinations(left, size):
            for second in combinations(right, size):
                mapping = dict(zip(first, second))
                yield [(edge, tuple(mapping[v] for v in edge))
                       for edge in source if all(v in mapping for v in edge)
                       and tuple(mapping[v] for v in edge) in target]


def check_samples():
    random = Random(1238)
    for _ in range(90):
        original = []
        for _ in range(2):
            vertices = sorted(random.sample(range(15), random.randrange(3, 8)))
            possible = list(combinations(vertices, 2))
            original.append(tuple(random.sample(possible, random.randrange(1, min(5, len(possible)) + 1))))
        left, right = original
        dense_left, dense_right = reduced(left), reduced(right)
        before = max(map(len, alignment_scores(left, right)))
        after = max(map(len, alignment_scores(dense_left, dense_right)))
        assert before == after
        assert via_reduction(left, right, 0)
        assert via_reduction(left, right, before)
        assert not via_reduction(left, right, before + 1)
        if after:
            domains = options(dense_left, dense_right, after)
            for matches in alignment_scores(dense_left, dense_right):
                if len(matches) == after:
                    assert all(match in domains[match[0]] for match in matches)


def check_asymmetric_endpoints():
    first, second = (0, 1), (2, 3)
    longer = (first, second)
    shorter = (first,)
    assert (second, first) in options(longer, shorter, 1)[second]
    assert (first, second) in options(shorter, longer, 1)[first]
    assert via_reduction(longer, shorter, 1)
    assert via_reduction(shorter, longer, 1)
    assert not via_reduction(longer, shorter, 2)


if __name__ == "__main__":
    check_samples()
    check_asymmetric_endpoints()
    print("Independent endpoint-restricted alignments and asymmetric deficit endpoints agree")
