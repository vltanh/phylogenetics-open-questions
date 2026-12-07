#!/usr/bin/env python3
"""Exact rational synthetic checks for a supplied singlet alignment."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import prod


class Model:
    """Rows are tuples of present columns, and parents precede their children."""

    def __init__(self, alphabet, rows, parents, phases, root_law, kernel, emission):
        self.domain = tuple(product(alphabet, repeat=3))
        self.parents = parents
        self.root_law = root_law
        self.kernel = kernel
        self.emission = emission
        self.slots = []
        self.actual = {}
        self.spans = {}
        for row, columns in enumerate(rows):
            slots = {}
            for ordinal, column in enumerate(columns, phases[row]):
                group, coordinate = divmod(ordinal, 3)
                variable = (row, group)
                slots[column] = (variable, coordinate)
                self.actual.setdefault(variable, {})[coordinate] = column
            self.slots.append(slots)
        for variable, actual in self.actual.items():
            self.spans[variable] = (min(actual.values()), max(actual.values()))
        self.columns = max((column for row in rows for column in row), default=-1) + 1

    def unmatched(self, variable, coordinate, parent):
        column = self.actual[variable].get(coordinate)
        return column is None or column not in self.slots[parent]

    def scan(self, observations, allowed=None):
        """Evaluate the proposal factors by introducing and forgetting variables."""
        spans = self.spans.copy()
        at_column = defaultdict(list)
        for (row, group), (start, finish) in self.spans.items():
            parent_var = (row, group)
            if self.parents[row] is None:
                at_column[start].append(((parent_var,), self.root_law))
            if allowed is not None:
                at_column[start].append(((parent_var,), allowed.__contains__))
            for child, parent in enumerate(self.parents):
                if parent != row:
                    continue
                proposal = (row, group, child)
                spans[proposal] = (start, finish)
                at_column[start].append(((parent_var, proposal), self.kernel))
                for i, column in self.actual[parent_var].items():
                    target = self.slots[child].get(column)
                    if target is not None:
                        child_var, j = target
                        match = lambda z, y, i=i, j=j: z[i] == y[j]
                        at_column[column].append(((proposal, child_var), match))

            if self.parents[row] is not None:
                for coordinate in range(3):
                    if self.unmatched(parent_var, coordinate, self.parents[row]):
                        probability = (
                            lambda word, i=coordinate: self.emission(word[i])
                        )
                        at_column[start].append(((parent_var,), probability))

        for (row, column), letter in observations.items():
            variable, coordinate = self.slots[row][column]
            observe = lambda word, i=coordinate, a=letter: word[i] == a
            at_column[column].append(((variable,), observe))

        begins, ends = defaultdict(list), defaultdict(set)
        for variable, (start, finish) in spans.items():
            begins[start].append(variable)
            ends[finish].add(variable)
        frontier, table = (), {(): Fraction(1)}
        for column in range(self.columns):
            incoming = tuple(begins[column])
            active = frontier + incoming
            retained = tuple(v for v in active if v not in ends[column])
            updated = defaultdict(Fraction)
            for present, probability in table.items():
                for new_values in product(self.domain, repeat=len(incoming)):
                    assignment = dict(zip(active, present + new_values))
                    weight = probability * prod(
                        factor(*(assignment[v] for v in scope))
                        for scope, factor in at_column[column]
                    )
                    if weight:
                        updated[tuple(assignment[v] for v in retained)] += weight
            frontier, table = retained, updated
        assert not frontier
        return table.get((), Fraction(0))

    def exhaustive(self, observations, allowed=None):
        """Independent sum over actual triplets, locally marginalizing proposals."""
        variables = tuple(self.actual)
        distribution = {}
        for x in self.domain:
            for y in self.domain:
                for matches in product((False, True), repeat=3):
                    distribution[x, y, matches] = sum(
                        (self.kernel(x, z) for z in self.domain
                         if all(z[i] == y[i] for i, keep in enumerate(matches) if keep)),
                        Fraction(0),
                    )
        # Store each parent-group link and the destination coordinate of every match.
        links = []
        for child, parent in enumerate(self.parents):
            if parent is None:
                continue
            for variable, positions in self.actual.items():
                if variable[0] == parent:
                    matches = {
                        i: self.slots[child][column] for i, column in positions.items()
                        if column in self.slots[child]
                    }
                    links.append((variable, matches))
        total = Fraction(0)
        for values in product(self.domain, repeat=len(variables)):
            if allowed is not None and any(value not in allowed for value in values):
                continue
            assigned = dict(zip(variables, values))
            visible = {
                (row, col): assigned[v][i]
                for row, slots in enumerate(self.slots) for col, (v, i) in slots.items()
            }
            if any(visible[location] != letter for location, letter in observations.items()):
                continue
            mass = Fraction(1)
            for variable, word in assigned.items():
                parent = self.parents[variable[0]]
                if parent is None:
                    mass *= self.root_law(word)
                else:
                    mass *= prod(self.emission(word[i])
                                 for i in range(3) if self.unmatched(variable, i, parent))
            for variable, matches in links:
                required = tuple(
                    assigned[matches[i][0]][matches[i][1]] if i in matches
                    else self.domain[0][i] for i in range(3)
                )
                mask = tuple(i in matches for i in range(3))
                mass *= distribution[assigned[variable], required, mask]
            total += mass
        return total


def binary_root(triplet):
    return Fraction(4 if triplet[0] == triplet[2] else 1, 20)


def reversible_kernel(parent, proposal):
    return (Fraction(parent == proposal) + binary_root(proposal)) / 2


def fair(_):
    return Fraction(1, 2)


def model(rows, parents, phases):
    return Model((0, 1), rows, parents, phases, binary_root, reversible_kernel, fair)


if __name__ == '__main__':
    left_root = model(((0, 1, 2), (0, 2)), (None, 0), (0, 0))
    assert left_root.scan({(1, 0): 0, (1, 2): 0}) == Fraction(2, 5)
    assert left_root.scan({(1, 0): 0}) == left_root.scan({(1, 2): 0}) == fair(0)
    long_zeros = {(0, i): 0 for i in range(3)}
    assert left_root.scan(long_zeros) == Fraction(1, 5)
    right_root = model(((0, 2), (0, 1, 2)), (None, 0), (0, 0))
    assert right_root.scan({(1, i): 0 for i in range(3)}) == Fraction(1, 8)
    print('PASS: the split-triplet probability is 2/5 vs singlet product 1/4')
    print('PASS: the two root orientations give long-row marginals 1/5 and 1/8')

    # All three rows have one codon, with complementary gaps and phases.
    gapped = model(((0, 1, 2), (0, 2), (1, 3)), (None, 0, 0), (0, 1, 0))
    observed_slots = ((1, 0), (1, 2), (2, 1), (2, 3))
    masses = []
    for state in product((0, 1), repeat=4):
        evidence = dict(zip(observed_slots, state))
        mass = gapped.scan(evidence)
        assert mass == gapped.exhaustive(evidence)
        masses.append(mass)
    assert sum(masses) == gapped.scan({}) == 1 and all(masses)

    # A two-letter deletion, an insertion, an empty row and terminal padding.
    broken = model(((0, 1, 2), (2, 3), ()), (None, 0, 0), (0, 0, 0))
    observed = {(1, 2): 0, (1, 3): 1}
    assert broken.scan(observed) == broken.exhaustive(observed) == Fraction(1, 4)
    empty_trunk = model(((), (0,), ()), (None, 0, 0), (0, 1, 0))
    assert empty_trunk.scan({(1, 0): 1}) == Fraction(1, 2)
    print('PASS: exhaustive likelihood and normalization with gaps, phase shifts and empty rows')

    gap_free = model(((0, 1, 2),) * 3, (None, 0, 0), (0,) * 3)
    y, z = (0, 1, 0), (1, 0, 0)
    evidence = {(tip, i): a for tip, word in ((1, y), (2, z))
                for i, a in enumerate(word)}
    usual_pruning = sum(binary_root(x) * reversible_kernel(x, y)
                        * reversible_kernel(x, z) for x in gap_free.domain)
    assert gap_free.scan(evidence) == usual_pruning

    allowed = {x for x in left_root.domain if x[0] == x[2]}
    support_prior = lambda word: Fraction(word in allowed, len(allowed))
    support_model = Model(
        (0, 1), ((0, 1, 2), (0, 2)), (None, 0), (0, 1), support_prior,
        lambda x, y: Fraction(x == y), fair,
    )
    denominator = support_model.scan({}, allowed)
    assert denominator == support_model.exhaustive({}, allowed) == Fraction(1, 2)
    possible = ((1, 0), (1, 2))
    restricted = [
        support_model.scan(dict(zip(possible, letters)), allowed) / denominator
        for letters in product((0, 1), repeat=2)
    ]
    assert sum(restricted) == 1
    print('PASS: codon-pruning reduction and positive conditional support normalization')
