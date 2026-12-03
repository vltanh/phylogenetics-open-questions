"""Exact checks on synthetic boxes, latent paths and confidence sets."""

from collections import Counter
from itertools import product

from calibrate import Bounds, Q, certify, likelihood, predictive_mass_and_witness
from synthetic import contract, observation, raw_block
import random


def literal(x, y, theta, correlated):
    """Enumerate each order of emitting a match or two single residues."""
    if len(x) != len(y):
        return Q(0), {}, None
    weights = {}
    for path in product((0, 1), repeat=len(x)):
        value = Q(1, 2)
        for a, b, move in zip(x, y, path):
            same = Q(3, 8) if a == b else Q(1, 8)
            match = same if correlated else Q(1, 4)
            value *= theta[move] * (match if move == 0 else Q(1, 4)) / 2
        weights[path] = value
    total = sum(weights.values())
    probabilities = {
        (i, i): sum(value for path, value in weights.items() if path[i] == 0) / total
        for i in range(len(x))
    }
    best = max(weights, key=weights.__getitem__)
    return total, probabilities, tuple(2 * i + move for i, move in enumerate(best)) + (2 * len(x),)


def verify_dag():
    pairs = 0
    for length in range(4):
        strings = tuple("".join(bits) for bits in product("01", repeat=length))
        for x, y in product(strings, repeat=2):
            for correlated in (True, False):
                target = observation(x, y, correlated)
                labels = tuple((i, i) for i in range(length)) + ((length, length),)
                for left, right in ((Q(1, 8), Q(3, 8)), (Q(3, 8), Q(5, 8)),
                                    (Q(2, 5), Q(2, 5)), (Q(7, 8), Q(7, 8))):
                    box = Bounds((left, 1 - right), (right, 1 - left))
                    intervals = target.posterior_bounds(box, labels)
                    common = target.common_best(box)
                    for p in (left, (left + right) / 2, right):
                        theta = p, 1 - p
                        total, probs, best = literal(x, y, theta, correlated)
                        dp_total, dp_events = target.messages(theta, labels=True)
                        assert dp_total == total
                        assert target.best(theta) == best
                        assert common is None or common == best
                        for label, (lo, hi) in intervals.items():
                            prob = probs.get(label, Q(0))
                            assert prob == dp_events.get(label, Q(0)) / dp_total
                            assert lo <= prob <= hi
                        pairs += 1
    return pairs


def verify_sampling():
    # Observe only the first symbols of a length-one block, a pre-specified
    # conditioning event whose probability is independent of p in this example.
    # Enumerate all ordered samples of length two from the conditional law.
    outcomes = list(product("01", repeat=2))
    points = tuple((Q(k, 8), 1 - Q(k, 8)) for k in (1, 3, 5, 7))
    mixture = tuple((Q(1, len(points)), theta) for theta in points)
    delta = Q(1, 2)
    errors = dict.fromkeys(points, Q(0))
    expectations = dict.fromkeys(points, Q(0))
    for sample in product(outcomes, repeat=2):
        evaluation = [observation(x, y, True) for x, y in sample]
        q, witness = predictive_mass_and_witness(evaluation, mixture)
        assert likelihood(Counter(evaluation), witness) >= q
        factor = 16  # P(both lengths one) = (1/4)^2 for every p.
        for point in points:
            l = likelihood(Counter(evaluation), point)
            expectations[point] += factor * l * q / l
            if l < delta * q:
                errors[point] += factor * l
    assert all(value == 1 for value in expectations.values())
    assert all(value <= delta for value in errors.values())


def verify_certificates():
    rng = random.Random(1917)
    raw = [raw_block(rng, Q(7, 8)) for _ in range(180)]
    mixture = tuple((Q(1, 4), (Q(k, 8), 1 - Q(k, 8))) for k in (1, 3, 5, 7))
    box = Bounds((Q(1, 8), Q(1, 8)), (Q(7, 8), Q(7, 8)))
    for correlated in (True, False):
        target = observation("0", "0", correlated)
        evaluation = [observation(x, y, correlated) for x, y in raw]
        q, point = predictive_mass_and_witness(evaluation, mixture)
        path, intervals, counts = certify(
            target, evaluation, q, Q(1, 20), box, 9, ((0, 0),), contract
        )
        if correlated:
            assert path == target.best(point) == (0, 2)
            assert intervals[(0, 0)] == (Q(3081, 5123), Q(21, 23))
            assert counts["likelihood"] == 40
        else:
            assert path is None
            assert intervals[(0, 0)] == (Q(1, 8), Q(7, 8))
            assert counts["likelihood"] == 0
            for dag in evaluation:
                assert dag.messages((Q(1, 8), Q(7, 8))) == dag.messages((Q(7, 8), Q(1, 8)))
            assert target.best((Q(1, 8), Q(7, 8))) != target.best((Q(7, 8), Q(1, 8)))


def main():
    evaluations = verify_dag()
    verify_sampling()
    verify_certificates()
    print(f"{evaluations} exact DAG/explicit-path evaluations and posterior intervals agree.")
    print("Exhaustive two-observation likelihood-ratio coverage passes.")
    print("The correlated example certifies the decoder; equal-law models force abstention.")


if __name__ == "__main__":
    main()
