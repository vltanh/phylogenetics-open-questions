"""Deterministic exact tests with a direct independent optimization oracle."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from random import Random

from decode import column_probabilities, parse_panel, select


def extend_by_singletons(lengths, columns):
    """Build a full alignment from an already ordered partial alignment."""
    last = [0] * len(lengths)
    answer = []
    for column in columns:
        for row, index in column:
            answer.extend([(row, before)] for before in range(last[row], index))
            last[row] = index + 1
        answer.append(column)
    for row, start in enumerate(last):
        answer.extend([(row, index)] for index in range(start, lengths[row]))
    return answer


def panel(lengths, weights_and_columns, penalty):
    return {"lengths": lengths, "penalty": penalty,
            "ensemble": [{"weight": weight,
                          "columns": extend_by_singletons(lengths, columns)}
                         for weight, columns in weights_and_columns]}


def direct_order_exists(columns):
    rows = [dict(column) for column in columns]

    @lru_cache(None)
    def feasible(indices):
        return not indices or any(
            all(position < rows[other][row]
                for row, position in rows[first].items()
                for other in indices if first != other and row in rows[other])
            and feasible(tuple(other for other in indices if other != first))
            for first in indices)

    return feasible(tuple(range(len(columns))))


def realized_loss(selected, alignment, penalty):
    exact = set(alignment) & set(selected)
    active = sum(len(column) for column in alignment if len(column) > 1)
    correct = sum(map(len, exact))
    retained = sum(map(len, selected))
    return active - correct + penalty * (retained - correct)


def direct_solution(data):
    _, alignments = parse_panel(data)
    candidates = sorted(column_probabilities(alignments))
    penalty = Fraction(data["penalty"])
    minimum = None
    for size in range(len(candidates) + 1):
        for subset in combinations(candidates, size):
            if direct_order_exists(subset):
                loss = sum(mass * realized_loss(subset, alignment, penalty)
                           for mass, alignment in alignments)
                if minimum is None or loss < minimum:
                    minimum = loss
    return minimum


def check_fragment_selection():
    data = panel([3, 1, 1, 2], [("1", [
        ((0, 0), (1, 0)), ((0, 2), (2, 0))
    ])], "1")
    result = select(data)
    assert result["retained_rows"] == [0, 1, 2]
    assert result["abstained_intervals"] == [[[1, 2]], [], [], [[0, 2]]]
    assert result["expected_loss"] == "0"
    assert sum(len(column["residues"]) for column in result["columns"]) == 4


def check_pairwise_map():
    columns = [tuple((row, index) for row in range(3)) for index in range(3)]
    a, b, c = columns
    data = panel([3] * 3, [("2/5", [b, c]), ("1/5", [a, b]),
                          ("1/5", [a, c]), ("1/5", [a])], "1")
    _, alignments = parse_panel(data)
    for pair in combinations(range(3), 2):
        projection = defaultdict(Fraction)
        for mass, alignment in alignments:
            matches = tuple(column[0][1] for column in alignment
                            if set(pair) <= {row for row, _ in column})
            projection[matches] += mass
        best = list(key for key in projection if projection[key] == max(projection.values()))
        assert best == [(1, 2)]
    assert {"residues": a, "probability": "3/5"} in select(data)["columns"]
    assert select(data)["expected_loss"] == str(direct_solution(data))


def check_unobserved_gap_context():
    early, late = ((0, 0), (1, 0)), ((0, 1), (1, 1))
    data = {"lengths": [2, 2, 1], "penalty": "1/2", "ensemble": [
        {"weight": "1/2", "columns": [[(2, 0)], early, [(0, 1)], [(1, 1)]]},
        {"weight": "1/2", "columns": [[(0, 0)], [(1, 0)], late, [(2, 0)]]},
    ]}
    _, alignments = parse_panel(data)
    context = {}
    for _, alignment in alignments:
        last_row_used = False
        for column in alignment:
            if len(column) > 1:
                context[column] = last_row_used
            if (2, 0) in column:
                last_row_used = True
    assert context[early] and not context[late]
    assert tuple(c["residues"] for c in select(data)["columns"]) == (early, late)
    assert Fraction(select(data)["expected_loss"]) == direct_solution(data)


def check_sharp_cycle():
    for size in range(2, 9):
        columns = [tuple(sorted(((index, 0), ((index - 1) % size, 1))))
                   for index in range(size)]
        alignments = [(str(Fraction(1, size)),
                       [columns[(removed + step) % size] for step in range(1, size)])
                      for removed in range(size)]
        data = panel([2] * size, alignments, str(size - 2))
        _, ensemble = parse_panel(data)
        assert len(set(column_probabilities(ensemble).values())) == 1
        assert next(iter(column_probabilities(ensemble).values())) == 1 - Fraction(1, size)
        assert not direct_order_exists(columns)
        assert all(direct_order_exists([c for j, c in enumerate(columns) if j != i])
                   for i in range(size))
        result = select(data)
        assert result["positive_candidates"] == size
        assert result["max_component_size"] == size
        assert len(result["columns"]) == size - 1
        data["penalty"] = str(size - 1)
        assert not select(data)["columns"]


def check_random_oracle():
    rng = Random(2181)
    for _ in range(100):
        lengths = [rng.randrange(1, 4) for _ in range(rng.randrange(2, 5))]
        ensemble = []
        for raw_mass in ["1/10", "2/10", "3/10", "4/10"]:
            positions = [0] * len(lengths)
            columns = []
            while positions != lengths:
                active = [row for row in range(len(lengths))
                          if positions[row] < lengths[row]]
                sampled = rng.sample(active, rng.randrange(1, len(active) + 1))
                columns.append([(row, positions[row]) for row in sampled])
                for row in sampled:
                    positions[row] += 1
            ensemble.append({"weight": raw_mass, "columns": columns})
        for penalty in ["0", "1/2", str(len(lengths) - 1)]:
            data = {"lengths": lengths, "ensemble": ensemble, "penalty": penalty}
            result = select(data)
            assert Fraction(result["expected_loss"]) == direct_solution(data)
            retained = tuple(column["residues"] for column in result["columns"])
            assert direct_order_exists(retained)
            if penalty == str(len(lengths) - 1):
                assert len(retained) == result["positive_candidates"]


def check_many_ordered_candidates():
    size = 10000
    columns = [tuple((row, index) for row in range(3)) for index in range(size)]
    result = select(panel([size] * 3, [("1", columns)], "1"))
    assert result["max_component_size"] == 1
    assert len(result["columns"]) == size
    assert result["expected_loss"] == "0"


if __name__ == "__main__":
    check_fragment_selection()
    check_pairwise_map()
    check_unobserved_gap_context()
    check_sharp_cycle()
    check_random_oracle()
    check_many_ordered_candidates()
    print("Fragment retention, pairwise-MAP and gap-context separations, and sharp cycles for 2–8 rows passed.")
    print("300 exact oracle comparisons and 10,000 compatible candidate columns passed.")
