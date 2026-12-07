"""Independent rational checks for the charged objective and posterior update."""

from fractions import Fraction as F
from itertools import product

from adaptive import (
    adaptive_survey,
    best_survey,
    binary_knots,
    global_grid_gap,
    potts_update,
    simplex_grid,
)


def dyadic_options(law, depth, level=0):
    dimension = len(next(iter(law)))
    origin = tuple(min(point[i] for point in law) for i in range(dimension))
    radius = 1-sum(origin)
    cost = sum(w*(radius**2-sum((x-a)**2 for x, a in zip(point, origin)))
               for point, w in law.items())
    active = {i for point in law for i, (x, a) in enumerate(zip(point, origin)) if x > a}
    yield max(1, len(active)), cost
    if depth == level or len(law) == 1:
        return
    scale = 2**(level+1)
    buckets = {}
    for point, weight in law.items():
        key = tuple(min(scale-1, int(scale*x)) for x in point)
        buckets.setdefault(key, {})[point] = weight
    for choices in product(*(tuple(dyadic_options(b, depth, level+1)) for b in buckets.values())):
        yield sum(charge for charge, _ in choices), sum(value for _, value in choices)


def check_charged_optimum():
    coordinates = ((0, 1, 7), (0, 2, 6), (1, 0, 7), (1, 1, 6),
                   (2, 5, 1), (3, 4, 1), (4, 4, 0), (4, 0, 4))
    law = {tuple(F(i, 8) for i in point): F(n, 36)
           for n, point in enumerate(coordinates, 1)}
    options = tuple(dyadic_options(law, 3))
    for budget in range(3, 12):
        output, gap = adaptive_survey(law, budget, 3)
        assert len(output) <= budget
        assert gap == min(cost for charge, cost in options if charge <= budget)


def conditional_product(law, eigenvalue, degree):
    q = len(next(iter(law)))
    transition = [[(1-eigenvalue)/q + eigenvalue*(parent == child)
                   for child in range(q)] for parent in range(q)]
    answer = {}
    for signals in product(law, repeat=degree):
        likelihoods = []
        for parent in range(q):
            joint = F(1, q)
            for signal in signals:
                joint *= sum(transition[parent][child]*q*law[signal]*signal[child]
                             for child in range(q))
            likelihoods.append(joint)
        mass = sum(likelihoods)
        if mass:
            posterior = tuple(value/mass for value in likelihoods)
            answer[posterior] = answer.get(posterior, 0)+mass
    return answer


def check_posterior_transition():
    point = (F(1, 2), F(3, 8), F(1, 8))
    law = {point[i:]+point[:i]: F(1, 3) for i in range(3)}
    for eigenvalue in (F(-1, 2), F(0), F(1, 3), F(1)):
        for degree in range(4):
            assert potts_update(law, eigenvalue, degree) == conditional_product(law, eigenvalue, degree)


def check_baseline_and_validation():
    law = {tuple(F(i != j, 2) for i in range(3)): F(1, 3) for j in range(3)}
    assert best_survey(law, 10, 0)[1] > 0
    assert best_survey(law, 10, 0, grid_denominator=2) == (law, F(0), "grid")
    for mesh in (1, 2, 3, 4):
        lattice = simplex_grid(law, mesh)
        assert all(sum(weight*point[i] for point, weight in lattice.items()) == F(1, 3)
                   for i in range(3))
        gap = sum(w*sum(x*x for x in p) for p, w in lattice.items()) - F(1, 2)
        assert gap == global_grid_gap(law, mesh)
    for invalid_call in (
        lambda: adaptive_survey({}, 1, 0),
        lambda: best_survey({(F(1),): F(1)}, 0, 0),
        lambda: best_survey(law, 3, 0, grid_denominator=2),
        lambda: binary_knots({F(1, 3): F(1)}, [], 0, abs),
        lambda: potts_update({(F(1), F(0)): F(1)}, F(1, 2), 2),
    ):
        try:
            invalid_call()
        except ValueError:
            continue
        raise AssertionError("invalid survey input")


if __name__ == "__main__":
    check_charged_optimum()
    check_posterior_transition()
    check_baseline_and_validation()
    print("Independent exact checks passed for charged pruning, the posterior transition and the fixed-grid baseline")
