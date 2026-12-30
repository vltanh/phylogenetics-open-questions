"""Exact checks on synthetic boxes, latent paths and confidence sets."""

from collections import Counter
from itertools import product
import random

from calibrate import AlignmentDAG, Bounds, Edge, Q, certify, likelihood, predictive_mass_and_witness
from synthetic import contract, observation, raw_block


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
    release_errors = dict.fromkeys(points, Q(0))
    false_fractions = dict.fromkeys(points, Q(0))
    target = observation("0", "0", True)
    label = (0, 0)
    alpha = Q(1, 3)
    target_events = {}
    for point in points:
        total, edge_events = target.messages(point, labels=True)
        target_events[point] = edge_events[label] / total
    for sample in product(outcomes, repeat=2):
        evaluation = [observation(x, y, True) for x, y in sample]
        q, witness = predictive_mass_and_witness(evaluation, mixture)
        assert likelihood(Counter(evaluation), witness) >= q
        factor = 16  # P(both lengths one) = (1/4)^2 for every p.
        masses = {point: likelihood(Counter(evaluation), point) for point in points}
        retained = [point for point, mass in masses.items() if mass >= delta * q]
        decoders = {target.best(point) for point in retained}
        report_match = min(target_events[point] for point in retained) >= 1 - alpha
        for point, l in masses.items():
            if len(decoders) == 1 and target.best(point) not in decoders:
                release_errors[point] += factor * l
            if report_match:
                false_fractions[point] += factor * l * (1 - target_events[point])
            expectations[point] += factor * l * q / l
            if l < delta * q:
                errors[point] += factor * l
    assert all(value == 1 for value in expectations.values())
    assert all(value <= delta for value in errors.values())
    assert all(release_errors[point] <= errors[point] for point in points)
    assert all(value <= alpha + (1 - alpha) * delta for value in false_fractions.values())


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


def verify_exact_boundaries():
    parameter_free = AlignmentDAG(2, (Edge(0, 1, Q(1), (), "fixed"),))
    point_box = Bounds((), ())
    assert point_box.halves() == ()
    q, witness = predictive_mass_and_witness([parameter_free], iter(((Q(1), ()),)))
    assert (q, witness) == (1, ())
    path, intervals, _ = certify(parameter_free, [parameter_free], q, Q(1, 2),
                                 point_box, 2, iter(("fixed",)), lambda box: box)
    assert (path, intervals) == ((0,), {"fixed": (1, 1)})

    # The first path wins a tie at the left corner and dominates elsewhere.
    tied = AlignmentDAG(2, (Edge(0, 1, Q(1), (0,), "first"), Edge(0, 1, Q(1), ())))
    box = Bounds((1,), (2,))
    left, right = box.halves()
    assert left.upper == right.lower == (Q(3, 2),)
    assert isinstance(left.upper[0], Q)
    assert tied.common_best(box) == tied.best((Q(4, 3),)) == (0,)
    path, intervals, _ = certify(tied, [], Q(1), Q(1, 2), box, 2,
                                 iter(("first",)), lambda box: box)
    assert (path, intervals) == ((0,), {"first": (Q(1, 2), Q(2, 3))})


def main():
    verify_dag()
    verify_sampling()
    verify_certificates()
    verify_exact_boundaries()
    print("Exact DAG likelihoods, ordered paths and posterior intervals agree with enumeration.")
    print("Finite likelihood coverage, release and expected false fraction bounds pass.")
    print("Correlated data certify the decoder, and the equal-law example abstains.")


if __name__ == "__main__":
    main()
