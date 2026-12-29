"""Check exact chart geodesics across sign changes and signed mean statistics."""

from fractions import Fraction as Q
from itertools import combinations, pairwise
import json
from pathlib import Path
import random

from signed_mean import Core, report, squared_distance, squared_norm, weighted_statistics


def interpolate(left, right, time):
    return tuple(x * (1 - time) + y * time for x, y in zip(left, right, strict=True))


def sign(x):
    return (x > 0) - (x < 0)


def assert_compatible(splits):
    assert all(A <= B or B <= A or not (A & B) for A, B in combinations(splits, 2))


def project(state, leaves):
    previous, split_lengths = state
    assert leaves <= previous
    result = {}
    for split, length in split_lengths.items():
        shrunk = split & leaves
        assert shrunk
        if len(split) > 1:
            assert min(len(shrunk), len(leaves - shrunk)) >= 2
        result[shrunk] = result.get(shrunk, 0) + length**2
    return result


def check_path(core, left, right):
    times = {Q(0), Q(1)}
    for x, y in zip(left, right, strict=True):
        if x*y < 0:
            times.add(x / (x - y))
    previous = core.state(left)
    previous_sides = tuple(map(sign, left))
    for begin, end in pairwise(sorted(times)):
        mid = (begin + end) / 2
        sides = tuple(map(sign, interpolate(left, right, mid)))
        first = core.state(interpolate(left, right, begin), sides)
        last = core.state(interpolate(left, right, end), sides)
        changing = {f"{i}:x" for i, (old, new) in enumerate(zip(previous_sides, sides, strict=True))
                    if old != new}
        shared = (previous[0] & first[0]) - changing
        assert project(previous, shared) == project(first, shared)
        assert_compatible(set(first[1]) | set(last[1]))
        distance = sum((first[1].get(key, 0) - last[1].get(key, 0))**2
                       for key in set(first[1]) | set(last[1]))
        assert distance == squared_distance(left, right) * (end - begin)**2
        previous = last
        previous_sides = sides
    target = core.state(right)
    assert project(previous, target[0]) == project(target, target[0])


def main():
    rng = random.Random(20261204)
    paths = stats = 0
    for _ in range(60):
        k = rng.randrange(2, 7)
        core = Core(Q(100), tuple((Q(100), Q(101), Q(3)) for _ in range(k)))
        points = [tuple(Q(rng.randrange(-5, 6)) for _ in range(k)) for _ in range(8)]
        weights = [Q(rng.randrange(1, 8)) for _ in points]
        r_squared = core.certificate(points)
        mean, variance, covariance = weighted_statistics(points, weights)
        assert squared_norm(mean) <= r_squared
        assert sum(covariance[i][i] for i in range(k)) == variance
        for left, right in combinations(points + [mean], 2):
            check_path(core, left, right)
            paths += 1
        for trial in points:
            cost = sum(w * squared_distance(p, trial)
                       for w, p in zip(weights, points, strict=True)) / sum(weights)
            assert cost == variance + squared_distance(trial, mean)
            stats += 1

    data = json.loads(Path(__file__).with_name("example.json").read_text())
    result = report(data)
    assert result["mean"] == ["0", "1/3"]
    assert result["frechet_variance"] == "56/9"
    assert "0:x" not in result["mean_tree"]["leaves"]
    assert "1:x" in result["mean_tree"]["leaves"]
    print(f"{paths} exact chart paths; {stats} variance checks")
    print("Example mean has one missing mobile leaf and one positive pendant of length 1/3")


if __name__ == "__main__":
    main()
