"""Independent exact incidence-matrix checks for circular split diversity."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
import json
import sys

from subtree_net import reconstruct


def row_rank(rows):
    echelon = {}
    for row in rows:
        row = [Fraction(x) for x in row]
        for col in range(len(row)):
            entry = row[col]
            if not entry:
                continue
            if col not in echelon:
                echelon[col] = [x / entry for x in row]
                break
            row = [x - entry * y for x, y in zip(row, echelon[col])]
    return len(echelon)


def circular_sides(order):
    # Represent a split by the interval that avoids the first taxon.
    return [frozenset(order[a:b]) for a in range(1, len(order))
            for b in range(a + 1, len(order) + 1)]


def check_incidence():
    for n in range(4, 10):
        order = (0, *range(n - 1, 0, -1))
        taxa = frozenset(order)
        sides = circular_sides(order)
        for m in range(2, n):
            subsets = list(map(frozenset, combinations(order, m)))
            visible = [max(len(side), n - len(side)) >= m for side in sides]
            incidence = []
            expected_rows = {}
            weights = [Fraction((i * i + 2 * n + m) % 9, 7) for i in range(len(sides))]
            for subset in subsets:
                row = [bool(subset & side) and bool(subset - side) for side in sides]
                assert all(value for value, see in zip(row, visible) if not see)
                incidence.append(row)
                expected_rows[sum(1 << i for i in subset)] = sum(
                    weight for value, weight in zip(row, weights) if value)
            rank = row_rank(incidence)
            assert rank == sum(visible)
            assert (rank == len(sides)) == (n >= 2 * m - 1)
            _, found = reconstruct(n, m, expected_rows)
            invisible_weight = sum((weight for weight, see in zip(weights, visible) if not see), Fraction(0))
            expected = {}
            for side, weight, see in zip(sides, weights, visible):
                if not see:
                    continue
                if min(len(side), n - len(side)) == 1:
                    weight += invisible_weight / m
                to_bits = lambda group: sum(1 << i for i in group)
                if weight:
                    expected[min(to_bits(side), to_bits(taxa - side))] = weight
            assert found == expected


def check_decimal_cli():
    number = '1.000000000000000000000000000000001'
    rows = ','.join(f'[[{i},{j}],{number}]' for i, j in combinations(range(4), 2))
    with TemporaryDirectory() as directory:
        input_file = Path(directory) / 'toy.json'
        input_file.write_text('{"n":4,"m":2,"rows":[' + rows + ']}')
        solver = Path(__file__).with_name('subtree_net.py')
        result = json.loads(check_output([sys.executable, '-B', str(solver), str(input_file)]))
    assert result['exact']
    assert len(result['weights']) == 4
    assert all(Fraction(weight) == Fraction(number) / 2 for _, weight in result['weights'])


if __name__ == '__main__':
    check_incidence()
    check_decimal_cli()
    print('PASS: exact circular incidence ranks, invisible masses and decimal CLI round trip')
