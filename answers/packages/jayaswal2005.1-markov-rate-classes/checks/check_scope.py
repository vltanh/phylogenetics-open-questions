"""Exact synthetic checks of scope, invariances and a likelihood derivative."""

from dataclasses import replace
from fractions import Fraction as Q
from itertools import product

from model import Model
from verify import fixture


def dual_product(terms):
    value, slope = Q(1), Q(0)
    for entry, derivative in terms:
        value, slope = value * entry, value * derivative + slope * entry
    return value, slope


def likelihood_direction_two_vertices(model, columns, assignment):
    """Differentiate an enumerated finite path sum by the product rule."""
    alphabet = range(model.q)
    emissions = []
    for obs in columns:
        by_class = []
        for depth in model.depths:
            value = slope = Q(0)
            for path in product(alphabet, repeat=2 * depth + 2):
                if (obs[0] is not None and obs[0] != path[0]) or (
                    obs[1] is not None and obs[1] != path[-1]
                ):
                    continue
                m0 = model.marginals[0][path[0]]
                terms = [(m0, Q(path[0] == assignment[0]) - m0)]
                for j, (x, y) in enumerate(zip(path, path[1:])):
                    source = j % 2
                    a, b = (x, y) if source == 0 else (y, x)
                    cell = model.joints[0][a][b]
                    mu = model.marginals[source][x]
                    next_cell = Q((a, b) == assignment)
                    next_mu = Q(x == assignment[source])
                    terms.append((cell / mu, ((next_cell - cell) * mu - cell * (next_mu - mu)) / mu**2))
                path_value, path_slope = dual_product(terms)
                value += path_value
                slope += path_slope
            by_class.append((value, slope))
        emissions.append(by_class)

    value = slope = Q(0)
    for classes in product(range(model.k), repeat=len(columns)):
        terms = [(model.initial[classes[0]], Q(0))]
        terms.extend((model.switch[a][b], Q(0)) for a, b in zip(classes, classes[1:]))
        terms.extend(emissions[i][c] for i, c in enumerate(classes))
        law, derivative = dual_product(terms)
        value += law
        slope += derivative
    return value, slope


def derivative_check(model):
    edge = Model((-1, 0), model.marginals[:2], model.joints[:1],
                 model.depths, model.initial, model.switch)
    columns = ((0, 1), (None, 0), (1, None))
    probability, _, _, root, expected, departure = edge.evaluate(columns)
    slopes = []
    for assignment in product(range(edge.q), repeat=edge.n):
        marginal = sum(
            ((root[a] if v == 0 else 0) - departure[v][a]) *
            (Q(a == assignment[v]) - edge.marginals[v][a]) / edge.marginals[v][a]
            for v in range(edge.n) for a in range(edge.q)
        )
        cells = sum(
            expected[0][a][b] * (Q((a, b) == assignment) - edge.joints[0][a][b]) /
            edge.joints[0][a][b] for a in range(edge.q) for b in range(edge.q)
        )
        direct_value, direct_slope = likelihood_direction_two_vertices(edge, columns, assignment)
        assert direct_value == probability
        assert direct_slope == probability * (marginal + cells)
        slopes.append(direct_slope)
    assert max(slopes) > 0
    improved, likelihood = edge.fit_step(columns)
    assert improved.evaluate(columns, counts=False) == likelihood > probability


def label_scope(model):
    permutation = (1, 0)
    relabeled = replace(model, marginals=[[model.marginals[0][a] for a in permutation],
                                        *model.marginals[1:]],
                        joints=[[table[a] for a in permutation] for table in model.joints])
    # The root state is hidden, so both models imply the same leaf likelihood.
    assert sum(model.joints[0][a][a] for a in range(model.q)) != sum(
        relabeled.joints[0][a][a] for a in range(model.q))
    for columns in product(((None, 0, 0), (None, 0, 1), (None, None, 1)), repeat=2):
        assert model.evaluate(columns, counts=False) == relabeled.evaluate(columns, counts=False)

    product_joints = [
        [[a * b for b in model.marginals[v]] for a in model.marginals[model.parent[v]]]
        for v in range(1, model.n)
    ]
    independent = replace(model, joints=product_joints)
    new_chain = replace(independent, initial=[Q(2, 3), Q(1, 3)],
                        switch=[[Q(1, 4), Q(3, 4)], [Q(1, 3), Q(2, 3)]])
    columns = ((None, 0, 0), (None, 0, 1), (None, 1, None))
    assert independent.products()[0] == independent.products()[1]
    assert independent.evaluate(columns, False) == new_chain.evaluate(columns, False)


def grid_scope(model):
    first = model.products()[1]
    deeper_joints = [
        [[model.marginals[model.parent[v]][a] * first[v][a][b] for b in range(model.q)]
         for a in range(model.q)]
        for v in range(1, model.n)
    ]
    # Exponents 3 and 9 on the original baseline equal exponents 1 and 3 on its cube.
    original_grid = replace(model, depths=(1, 4))
    reparametrized = replace(model, joints=deeper_joints)
    assert original_grid.products() == reparametrized.products()
    columns = ((None, 0, 0), (None, 1, 1))
    assert original_grid.evaluate(columns, False) == reparametrized.evaluate(columns, False)


def validates(model):
    bad_models = (
        {"parent": ()}, {"marginals": []}, {"switch": [[]]},
        {"marginals": [[Q(1)], *model.marginals[1:]]},
        {"depths": (0, Q(1, 2))}, {"parent": (-1, 0.0, 0)},
        {"joints": [[[Q(1)]], model.joints[1]]},
    )
    for fields in bad_models:
        try:
            replace(model, **fields)
        except ValueError:
            pass
        else:
            raise AssertionError(f"Invalid model accepted: {fields}")
    for invalid in ((None, 2, 0), (None, True, 0), (None, 0), (None, 0, 0, 0)):
        try:
            model.evaluate((invalid,))
        except ValueError:
            pass
        else:
            raise AssertionError(f"Invalid observation accepted: {invalid!r}")
    singleton = Model((-1, 0), [[1], [1]], [[[1]]], (1,), [1], [[1]])
    assert isinstance(singleton.evaluate(((None, 0),), False), Q)


if __name__ == "__main__":
    model = fixture()
    derivative_check(model)
    label_scope(model)
    grid_scope(model)
    validates(model)
    print("Exact likelihood derivative, label and grid equivalences, and input checks passed")
