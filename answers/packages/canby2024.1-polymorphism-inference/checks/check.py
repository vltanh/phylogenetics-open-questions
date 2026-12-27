#!/usr/bin/env python3
"""Check the clock bounds on the cap-two process and check rate rescaling."""

from collections import defaultdict
from math import exp, isclose


def step(state, birth, death, dominating_rate):
    """One uniformized step on (surviving ancestral labels, total count)."""
    mask, size = state
    transition = defaultdict(float)
    if size == 1:
        transition[mask, 2] += birth / dominating_rate
        transition[state] += 1 - birth / dominating_rate
    else:
        ancestral = [bit for bit in (1, 2) if bit & mask]
        for bit in ancestral:
            transition[mask ^ bit, 1] += death / (2 * dominating_rate)
        transition[mask, 1] += (2 - len(ancestral)) * death / (2 * dominating_rate)
        transition[state] += 1 - death / dominating_rate
    return {target: mass for target, mass in transition.items() if mass > 0}


def propagate(start, time, birth, death, last_term=45):
    dominating_rate = max(birth, death)
    mean = time * dominating_rate
    mass = exp(-mean)
    current = {start: 1.0}
    result = defaultdict(float)
    for index in range(last_term + 1):
        for state, probability in current.items():
            result[state] += mass * probability
        following = defaultdict(float)
        for state, probability in current.items():
            for target, weight in step(state, birth, death, dominating_rate).items():
                following[target] += probability * weight
        current = following
        mass *= mean / (index + 1)
    assert isclose(sum(result.values()), 1.0, abs_tol=1e-13)
    return result


def population(shared, height, birth, death):
    prefix = propagate((1, 1), shared, birth, death)
    values = [0.0, 0.0, 0.0]
    for ancestor_size in (1, 2):
        weight = sum(p for (_, size), p in prefix.items() if size == ancestor_size)
        ancestor_mask = (1 << ancestor_size) - 1
        desc = propagate((ancestor_mask, ancestor_size), height - shared, birth, death)
        for (left_mask, left_size), left_probability in desc.items():
            for (right_mask, right_size), right_probability in desc.items():
                overlap = (left_mask & right_mask).bit_count()
                scores = (
                    float(overlap == left_size == right_size),
                    overlap / (left_size + right_size - overlap),
                    overlap / (left_size * right_size),
                )
                for index, score in enumerate(scores):
                    values[index] += weight * left_probability * right_probability * score
    return values


def segment(start, segment_id, time, budget, birth, death):
    """Propagate sets with named births. Missing mass goes to the cemetery."""
    rate = max(birth, death)
    mass = exp(-time * rate)
    current = {(start, 0): 1.0}
    result = defaultdict(float)
    for index in range(46):
        following = defaultdict(float)
        for (labels, count), probability in current.items():
            result[labels] += mass * probability
            hazard = birth if len(labels) == 1 else death
            change = hazard * probability / rate
            following[labels, count] += probability - change
            if len(labels) == 1:
                if count < budget:
                    larger = labels | {(segment_id, count)}
                    following[larger, count + 1] += change
            else:
                for label in labels:
                    following[labels - {label}, count] += change / len(labels)
        current = following
        mass *= time * rate / (index + 1)
    return result


def killed_scores(depth, height, budget, birth, death):
    root = frozenset({("root", 0)})
    results = [0.0] * 3
    for ancestor, prior in segment(root, "prefix", depth, budget, birth, death).items():
        left = segment(ancestor, "left", height - depth, budget, birth, death)
        right = segment(ancestor, "right", height - depth, budget, birth, death)
        for a, pa in left.items():
            for b, pb in right.items():
                weight = prior * pa * pb
                overlap = len(a & b)
                results[0] += weight * (a == b)
                results[1] += weight * overlap / len(a | b)
                results[2] += weight * overlap / (len(a) * len(b))
    return results


def check_truncation():
    """Compare explicit segment budgets to the unbounded ancestral mask calculation."""
    birth, death, height = 0.8, 1.2, 1.0
    for depth in (0.0, 0.4, 1.0):
        target = population(depth, height, birth, death)
        previous = [0.0] * 3
        mass = exp(-birth * height)
        tail = 1.0
        for budget in range(5):
            result = killed_scores(depth, height, budget, birth, death)
            tail -= mass
            mass *= birth * height / (budget + 1)
            for lower, current, limit in zip(previous, result, target):
                assert lower <= current + 1e-13
                assert -1e-13 <= limit - current <= 3 * tail + 1e-13
                if budget == 0:
                    assert isclose(current, exp(-birth * (2 * height - depth)),
                                   rel_tol=0, abs_tol=1e-13)
            previous = result


def main():
    for height in (0.5, 1.0, 2.5):
        for birth, death in ((0.1, 0.0), (0.8, 0.6), (1.3, 2.0)):
            depths = [height * i / 10 for i in range(11)]
            similarities = [population(t, height, birth, death) for t in depths]
            for i, u in enumerate(depths):
                for j in range(i + 1, len(depths)):
                    v = depths[j]
                    factors = (1.0, 2/3, 0.25)
                    for k, factor in enumerate(factors):
                        gap = factor * birth * (v - u) * exp(
                            -birth * u - (birth + death) * (2 * height - v - u))
                        assert similarities[j][k] - similarities[i][k] >= gap - 1e-13
            for scale in (0.5, 1.7, 3.0):
                changed = population(0.4 * height * scale, height * scale,
                                     birth / scale, death / scale)
                assert all(isclose(a, b, rel_tol=0, abs_tol=1e-13)
                           for a, b in zip(similarities[4], changed))
    check_truncation()
    print("Clock, truncation and rate rescaling checks passed.")


if __name__ == "__main__":
    main()
