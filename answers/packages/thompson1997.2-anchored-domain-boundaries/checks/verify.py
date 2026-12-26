"""Compare exact recurrence and boundary ties to path and tuple enumeration."""
from fractions import Fraction
from itertools import product
from random import Random

from domain_boundaries import (
    Homologue,
    domain_boundaries,
    endpoint_scores,
    perturbation_band,
    smith_waterman_seed,
)


def enumerate_from(sample, direction):
    """Brute enumerate every finite path away from the seed."""
    endpoints = {}
    m, n = len(sample.scores), len(sample.scores[0])

    def visit(q, t, state, score):
        if state == "match":
            key = (q, t)
            if key not in endpoints or score > endpoints[key]:
                endpoints[key] = score
        q_next, t_next = q + direction, t + direction
        q_inside, t_inside = 0 <= q_next < m, 0 <= t_next < n
        if q_inside and t_inside:
            visit(q_next, t_next, "match", score + sample.scores[q_next][t_next])
        if q_inside and state != "target":
            visit(q_next, t, "query", score - sample.query_gap[state == "query"])
        if t_inside and state != "query":
            visit(q, t_next, "target", score - sample.target_gap[state == "target"])

    visit(*sample.anchor, "match", 0)
    return endpoints


def explicit_tuples(samples):
    """Form all endpoint tuples with common ordered query boundaries."""
    start_choices = [enumerate_from(sample, -1) for sample in samples]
    end_choices = [enumerate_from(sample, 1) for sample in samples]
    anchor_value = sum(
        sample.weight * sample.scores[sample.anchor[0]][sample.anchor[1]] for sample in samples
    )
    best_score, best_tuples = None, set()
    for starts in product(*start_choices):
        if len({q for q, _ in starts}) != 1:
            continue
        for ends in product(*end_choices):
            if len({q for q, _ in ends}) != 1:
                continue
            score = anchor_value + sum(
                sample.weight * (start_choices[i][starts[i]] + end_choices[i][ends[i]])
                for i, sample in enumerate(samples)
            )
            if best_score is None or score > best_score:
                best_score, best_tuples = score, {(starts, ends)}
            elif score == best_score:
                best_tuples.add((starts, ends))
    return best_score, best_tuples


def expanded_tuples(result):
    if result is None:
        return None, set()
    return result["score"], {
        (tuple((left, t) for t in starts), tuple((right, t) for t in ends))
        for left, a in result["starts"].items()
        for right, b in result["ends"].items()
        for starts in product(*a)
        for ends in product(*b)
    }


def random_sample(rng, m, n):
    matrix = [
        [Fraction(rng.randrange(-4, 6), rng.randrange(1, 4)) for _ in range(n)]
        for _ in range(m)
    ]
    qgap = tuple(rng.randrange(4) for _ in range(2))
    tgap = tuple(rng.randrange(4) for _ in range(2))
    return Homologue(matrix, (rng.randrange(m), rng.randrange(n)), qgap, tgap, Fraction(rng.randrange(1, 3)))


def check_seed(sample):
    m, n = len(sample.scores), len(sample.scores[0])
    best_local = 0
    for q, t in product(range(m), range(n)):
        candidate = Homologue(sample.scores, (q, t), sample.query_gap, sample.target_gap)
        best_local = max(best_local, sample.scores[q][t] + max(enumerate_from(candidate, 1).values()))
    anchor = smith_waterman_seed(sample.scores, sample.query_gap, sample.target_gap)
    if best_local == 0:
        assert anchor is None
        return
    assert anchor is not None
    q, t = anchor
    candidate = Homologue(sample.scores, anchor, sample.query_gap, sample.target_gap)
    assert best_local == sample.scores[q][t] + sum(
        max(enumerate_from(candidate, direction).values()) for direction in (-1, 1)
    )


def check_perturbation(samples, baseline, rng):
    epsilon = Fraction(1, 4)
    altered = [
        Homologue(
            [[value + rng.choice((-epsilon, 0, epsilon)) for value in row] for row in sample.scores],
            sample.anchor,
            tuple(cost + rng.choice((0, epsilon)) for cost in sample.query_gap),
            tuple(cost + rng.choice((0, epsilon)) for cost in sample.target_gap),
            sample.weight,
        )
        for sample in samples
    ]
    new = domain_boundaries(altered)
    if baseline is None:
        assert new is None
        return
    left = epsilon * sum(sample.weight * sum(sample.anchor) for sample in samples)
    right = epsilon * sum(
        sample.weight * (len(sample.scores) + len(sample.scores[0]) - 2 - sum(sample.anchor))
        for sample in samples
    )
    assert set(new["starts"]) <= perturbation_band(baseline["left"], left)
    assert set(new["ends"]) <= perturbation_band(baseline["right"], right)


def main():
    rng = Random(19972)
    endpoint_checks = 0
    for _ in range(800):
        m, n = rng.randrange(1, 7), rng.randrange(1, 7)
        sample = random_sample(rng, m, n)
        for direction in (-1, 1):
            assert endpoint_scores(sample, direction) == enumerate_from(sample, direction)
            endpoint_checks += 1
        check_seed(sample)

    for _ in range(700):
        m = rng.randrange(1, 6)
        samples = [random_sample(rng, m, rng.randrange(1, 6)) for _ in range(rng.randrange(1, 4))]
        result = domain_boundaries(samples)
        assert expanded_tuples(result) == explicit_tuples(samples)
        check_perturbation(samples, result, rng)

    diagonals = [[-5, 3, -1, 4, -2, 4, -5], [-5, 1, -2, 4, -1, 1, -5]]
    example = [
        Homologue([[row[i] if i == j else -100 for j in range(7)] for i in range(7)], (3, 3), (100, 100), (100, 100))
        for row in diagonals
    ]
    result = domain_boundaries(example)
    assert result["score"] == 11
    assert result["starts"] == {1: [[1], [1]]}
    assert result["ends"] == {5: [[5], [5]]}
    print(f"{endpoint_checks:,} anchored endpoint tables, 800 local seeds, and 700 group tie and perturbation checks passed")


if __name__ == "__main__":
    main()
