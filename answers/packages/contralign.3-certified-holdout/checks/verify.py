"""Independent small-path evaluations and certificate examples."""

from decimal import Decimal, localcontext
from random import Random

from certify import Edge, Example, box_certificate, one_feature_alignment, prepare_anchor
from interval import Interval


def enumerate_features(example, allowed_only):
    def visit(vertex, counts):
        if vertex == len(example.edges) - 1:
            yield counts
        for edge in example.edges[vertex]:
            if edge.allowed or not allowed_only:
                yield from visit(edge.target, tuple(a + b for a, b in zip(counts, edge.features)))
    return list(visit(0, (0,) * example.dimension))


def literal_moments(paths, weights):
    factors = [sum(w * v for w, v in zip(weights, path)).exp() for path in paths]
    partition = sum(factors)
    means = [sum(t * f for t, f in zip(group, factors)) / partition for group in zip(*paths)]
    return partition, means


def literal_loss(paths, weights):
    complete, allowed = paths
    z, mean = literal_moments(complete, weights)
    a, restricted_mean = literal_moments(allowed, weights)
    return z.ln() - a.ln(), [u - v for u, v in zip(mean, restricted_mean)]


def check_dp():
    rng = Random(151)
    for _ in range(100):
        size = rng.randint(2, 6)
        dim = rng.randint(1, 4)
        edges = []
        for i in range(size):
            outgoing = [Edge(j, tuple(rng.randint(-2, 3) for _ in range(dim)), rng.choice((True, False)))
                        for j in range(i + 1, size) if rng.random() < 0.7]
            if i + 1 < size:
                outgoing.append(Edge(i + 1, (0,) * dim))
            edges.append(tuple(outgoing))
        example = Example(tuple(edges), dim)
        saved = []
        weights = tuple(Decimal(rng.randint(-9, 9)) / 8 for _ in range(dim))
        for allowed_only in (False, True):
            paths = enumerate_features(example, allowed_only)
            count, widths = example.domain(allowed_only)
            assert count == len(paths)
            assert widths == tuple(max(vec) - min(vec) for vec in zip(*paths))
            z, mean = example.moments(tuple(map(Interval.point, weights)), allowed_only)
            with localcontext() as guard:
                guard.prec = 95
                expected_z, expected_mean = literal_moments(paths, weights)
                assert z.contains(expected_z)
                assert all(v.contains(g) for v, g in zip(mean, expected_mean))
            saved.append(paths)
        value, gradient = example.loss(tuple(map(Interval.point, weights)))
        with localcontext() as guard:
            guard.prec = 95
            expected_value, expected_gradient = literal_loss(saved, weights)
            assert value.contains(expected_value)
            assert all(v.contains(g) for v, g in zip(gradient, expected_gradient))


def loss_at_solution(penalty, train_paths, hold_paths):
    with localcontext() as guard:
        guard.prec = 80
        lo, hi = Decimal(-10), Decimal(10)
        for _ in range(220):
            mid = (lo + hi) / 2
            _, gradient = literal_loss(train_paths, (mid,))
            if gradient[0] + penalty * mid > 0:
                hi = mid
            else:
                lo = mid
        return literal_loss(hold_paths, ((lo + hi) / 2,))[0]


def paths_of(example):
    return tuple(enumerate_features(example, allowed) for allowed in (False, True))


def check_certificates():
    training = one_feature_alignment(2, 2, {(1, 1)})
    holdout = one_feature_alignment(2, 3, {(1, 2)})
    train_paths, hold_paths = paths_of(training), paths_of(holdout)
    best = box_certificate(prepare_anchor([training], [holdout], (".6",)), (1,), (1,))
    zero_anchor = prepare_anchor([training], [holdout], (0,))
    discarded = box_certificate(zero_anchor, (4,), (100,))
    assert best["loss"].contains(loss_at_solution(Decimal(1), train_paths, hold_paths))
    assert best["loss"].hi < discarded["loss"].lo
    for penalty in range(4, 101):
        assert discarded["loss"].contains(loss_at_solution(Decimal(penalty), train_paths, hold_paths))
    assert box_certificate(zero_anchor, (".2",), (".2",)) is None

    many_good = Example(((Edge(1, (0,)),) * 100 + (Edge(1, (2,)),) * 100 +
                         (Edge(1, (1,), False),), ()), 1)
    certificate = box_certificate(prepare_anchor([many_good], [holdout], (0,)), (".04",), (".06",))
    assert certificate["curvature"][0] > Decimal(".026")
    assert certificate["loss"].contains(loss_at_solution(
        Decimal(".05"), paths_of(many_good), hold_paths
    ))
    bad_domain = Example(((Edge(1, (0,), False),), ()), 1)
    try:
        prepare_anchor([bad_domain], [holdout], (0,))
    except ValueError:
        pass
    else:
        raise AssertionError("a contradictory partial annotation should be reported")
    return best, discarded, certificate


if __name__ == "__main__":
    check_dp()
    best, discarded, certificate = check_certificates()
    print("100 synthetic path examples checked against independent enumeration.")
    print("97 boxed penalties checked against independent scalar optimization.")
    print("Holdout at the candidate penalty 1:", best["loss"])
    print("Holdout across the excluded interval [4, 100]:", discarded["loss"])
    print("Posterior-mass curvature lower bound in the enriched path example:",
          certificate["curvature"][0])
