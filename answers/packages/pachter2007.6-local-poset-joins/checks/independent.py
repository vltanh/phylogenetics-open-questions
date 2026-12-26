"""Check order-join boundary cases and exact rational cut certificates."""

from fractions import Fraction as Q
from itertools import permutations, product
import json

from local_joins import Join, LocalPoset, forest_joins, try_join
from verify import literal_batch, sets


def repeat_row_residues():
    """A join compares every residue in each shared row across the two cones."""
    base = (
        ((0, 5), (0, 1)),
        ((1, 0),),
        ((2, 0),),
        ((0, 3), (0, 7)),
    )
    for left, right in product(permutations(base[0]), permutations(base[3])):
        poset = LocalPoset((left, base[1], base[2], right), frozenset({(0, 1), (2, 3)}))
        candidate = Join(1, 2, Q(1))
        assert not literal_batch(poset, [candidate])
        assert poset.row_violation(1, 2) == (0, 5, 3)
        assert try_join(poset, 1, 2) is None
        assert forest_joins(poset, [candidate]).cut == (0,)
    good = LocalPoset((((0, 5), (0, 1)), ((0, 8), (0, 7))), frozenset())
    joined = try_join(good, 0, 1)
    assert joined is not None and joined.columns == good.columns


def weighted_conflicts():
    """Two overlapping demands may prefer a shared cut or separate cuts."""
    state = LocalPoset((((0, 1),), ((1, 1),), ((0, 0),), ((1, 0),)), frozenset())
    left, right = Q(1, 2), Q(2, 3)
    exact_costs = []
    for middle in (Q(0), Q(1), left + right, Q(5, 4)):
        weights = (left, middle, right)
        joins = tuple(Join(i, i + 1, weight) for i, weight in enumerate(weights))
        solution = forest_joins(state, joins)
        cost = sum(weights[i] for i in solution.cut)
        assert cost == min(middle, left + right)
        assert sum(mass for _, mass in solution.path_packing) == cost
        assert all(path in ((0, 1), (1, 2)) and mass > 0 for path, mass in solution.path_packing)
        assert all(sum(mass for path, mass in solution.path_packing if i in path) <= weight
                   for i, weight in enumerate(weights))
        optimum = Q(0)
        for kept in sets(len(joins)):
            ordering_results = {literal_batch(state, pattern)
                                for pattern in permutations(tuple(joins[i] for i in kept))}
            assert len(ordering_results) == 1
            if True in ordering_results:
                optimum = max(optimum, sum(weights[i] for i in kept))
        assert optimum == sum(weights[i] for i in solution.kept)
        exact_costs.append(str(cost))
    return exact_costs


if __name__ == "__main__":
    repeat_row_residues()
    print(json.dumps({
        "repeat_row_cross_cone_witness": True,
        "rational_cut_and_packing_costs": weighted_conflicts(),
        "forest_legality_independent_of_insertion_order": True,
    }, indent=2))
