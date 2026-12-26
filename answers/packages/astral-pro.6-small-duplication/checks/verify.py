"""Check the path-union identity and the explicit rate cutoff on small examples."""

from decimal import Decimal, localcontext
from itertools import combinations, product


def check_path_union():
    # Balanced four-taxon core plus two side leaves and a stem.
    lengths = [3, 7, 5, 2, 11, 13, 12, 4, 10, 8, 14]
    paths = {
        "A": {0, 1, 3, 6},
        "B": {0, 1, 3, 7},
        "C": {0, 1, 8},
        "D": {0, 2, 4},
        "E": {0, 2, 5, 9},
        "F": {0, 2, 5, 10},
    }
    loss_rate = Decimal("0.037")
    unmarked = [(-loss_rate * length).exp() for length in lengths]
    marks = []
    for presence in product([False, True], repeat=len(lengths)):
        weight = Decimal(1)
        for edge, lost in enumerate(presence):
            weight *= 1 - unmarked[edge] if lost else unmarked[edge]
        survivors = {x for x, path in paths.items() if not any(presence[i] for i in path)}
        marks.append((survivors, weight))
    assert abs(sum(weight for _, weight in marks) - 1) < Decimal("1e-42")
    for quartet in combinations(paths, 4):
        selected = set(quartet)
        path_union = set.union(*(paths[x] for x in quartet))
        path_length = sum(lengths[i] for i in path_union)
        expected = (-loss_rate * path_length).exp()
        actual = sum(weight for survivors, weight in marks if selected <= survivors)
        assert abs(actual - expected) < Decimal("1e-42"), quartet
    return len(marks), len(list(combinations(paths, 4)))


def check_rate_cutoff():
    paths = [Decimal(h) for h in ["2", "3", "5", "7"]]
    maximum = max(paths)
    total = Decimal(14)
    test_count = 0
    for loss in map(Decimal, ["0", "0.1", "0.9", "4"]):
        for internal in map(Decimal, ["0.007", "0.3", "1.8"]):
            signal = (-loss * total).exp() * (1 - (-internal).exp())
            cutoff = (1 + signal / len(paths)).ln() / (total + maximum)
            assert cutoff > 0
            for multiplier in map(Decimal, ["0", "0.5", "0.99999"]):
                duplication = multiplier * cutoff
                p_no_birth = (-duplication * total).exp()
                expected_counts = sum((duplication * h).exp() for h in paths)
                bad_exposure = expected_counts - len(paths) * p_no_birth
                margin = p_no_birth * signal - bad_exposure
                coarse = (len(paths) + signal) * p_no_birth
                coarse -= len(paths) * (duplication * maximum).exp()
                assert Decimal(0) < coarse and coarse <= margin + Decimal("1e-57")
                test_count += 1
    return test_count


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 60
        mark_patterns, quartets = check_path_union()
        rates = check_rate_cutoff()
    print(f"Path-union calculation passed for {mark_patterns} mark patterns and {quartets} quartets.")
    print(f"Explicit positive-rate bound passed for {rates} parameter choices.")
