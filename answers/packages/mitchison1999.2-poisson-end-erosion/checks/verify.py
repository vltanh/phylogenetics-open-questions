"""Check one-block pruning and count-weighted concatenation against enumeration."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, exp, factorial, isclose, prod


LETTERS = (0, 1)
INTERVALS = ((), (0,), (1,), (0, 1))
PARENT = (None, 0, 0, 2, 2)
LEAVES = (1, 3, 4)
EROSION = {
    (): {(): F(1)},
    (0,): {(0,): F(3, 4), (): F(1, 4)},
    (1,): {(1,): F(2, 3), (): F(1, 3)},
    (0, 1): {(0, 1): F(1, 3), (0,): F(1, 4), (1,): F(1, 6), (): F(1, 4)},
}
PROFILE = ((F(1, 3), F(2, 3)), (F(3, 5), F(2, 5)))
SYMBOL = tuple(
    tuple(tuple(F(2, 3) * (a == b) + F(1, 3) * p[b] for b in LETTERS) for a in LETTERS)
    for p in PROFILE
)


def subtree(node):
    selected = {node}
    for child, parent in enumerate(PARENT):
        if parent in selected:
            selected.add(child)
    return tuple(sorted(selected))


def generate_block_marks(origin, age_row):
    """Enumerate the interval and currently retained symbols jointly."""
    nodes = subtree(origin)
    output = defaultdict(F)

    def visit(history, probability):
        if len(history) == len(nodes):
            mark = tuple(history[i][1] if i in history else () for i in LEAVES)
            output[mark] += probability
            return
        node = nodes[len(history)]
        if node == origin:
            interval_rows = age_row
            inherited = {}
        else:
            previous_interval, previous_word = history[PARENT[node]]
            interval_rows = EROSION[previous_interval]
            inherited = dict(zip(previous_interval, previous_word, strict=True))
        for interval, interval_probability in interval_rows.items():
            for word in product(LETTERS, repeat=len(interval)):
                symbol_probability = prod(
                    PROFILE[j][symbol] if node == origin else SYMBOL[j][inherited[j]][symbol]
                    for j, symbol in zip(interval, word, strict=True)
                )
                history[node] = (interval, word)
                visit(history, probability * interval_probability * symbol_probability)
        del history[node]

    visit({}, F(1))
    return output


def prune(origin, states, edge, root, evidence):
    values = {}
    for node in reversed(subtree(origin)):
        children = [v for v, parent in enumerate(PARENT) if parent == node]
        values[node] = {
            x: F(node not in evidence or evidence[node] == x) * prod(
                sum(edge(x, y) * values[v][y] for y in states) for v in children
            )
            for x in states
        }
    return sum(root(x) * values[origin][x] for x in states)


def factor_block_mark(origin, age_row, mark):
    nodes = subtree(origin)
    choices = [
        tuple(i for i in INTERVALS if len(i) == len(word)) if leaf in nodes else ((),)
        for leaf, word in zip(LEAVES, mark, strict=True)
    ]
    if any(y for i, y in zip(LEAVES, mark, strict=True) if i not in nodes):
        return F(0)
    total = F(0)
    for intervals in product(*choices):
        retained = {
            leaf: interval
            for leaf, interval in zip(LEAVES, intervals, strict=True) if leaf in nodes
        }
        structural = prune(
            origin, INTERVALS, lambda x, y: EROSION[x].get(y, F(0)),
            lambda x: age_row.get(x, F(0)), retained
        )
        emissions = [
            dict(zip(interval, word, strict=True))
            for interval, word in zip(intervals, mark, strict=True)
        ]
        site_factors = []
        for j in LETTERS:
            observed = {leaf: y[j] for leaf, y in zip(LEAVES, emissions, strict=True) if j in y}
            site_factors.append(prune(
                origin, LETTERS, lambda x, y: SYMBOL[j][x][y], lambda x: PROFILE[j][x], observed
            ))
        total += structural * prod(site_factors)
    return total


def prefix_coefficients(words, intensities, cap, counts):
    target = tuple(map(len, words))
    prefixes = tuple(product(*(range(n + 1) for n in target)))
    previous = {tuple(0 for _ in target): F(1)}
    totals = [previous.get(target, F(0))]
    for _ in range(counts):
        current = {}
        for m in prefixes:
            weight = F(0)
            for d in product(*(range(min(h, cap) + 1) for h in m)):
                if any(d):
                    earlier = tuple(h - a for h, a in zip(m, d, strict=True))
                    mark = tuple(word[j:h] for word, j, h in zip(words, earlier, m, strict=True))
                    weight += previous.get(earlier, F(0)) * intensities.get(mark, F(0))
            if weight:
                current[m] = weight
        totals.append(current.get(target, F(0)))
        previous = current
    return totals


def exhaustive_coefficients(intensities, length):
    table = defaultdict(F)
    for marks in product(intensities, repeat=length):
        words = tuple(sum((mark[i] for mark in marks), ()) for i in range(len(LEAVES)))
        table[words] += prod(intensities[mark] for mark in marks)
    return table


def verify():
    words = tuple(sum((list(product(LETTERS, repeat=n)) for n in range(3)), []))
    marks = tuple(product(words, repeat=len(LEAVES)))
    mixtures = ((0, {(0, 1): F(1)}), (2, EROSION[(0, 1)]), (4, EROSION[(0, 1)]))
    mixed = defaultdict(F)
    for (origin, age), source_mass in zip(mixtures, (F(2, 3), F(1, 5), F(1, 7)), strict=True):
        detailed = generate_block_marks(origin, age)
        assert sum(detailed.values()) == 1
        for mark in marks:
            assert detailed[mark] == factor_block_mark(origin, age, mark)
            mixed[mark] += source_mass * detailed[mark]
    visible = {y: mass for y, mass in mixed.items() if any(y) and mass}
    hidden = mixed[((), (), ())]
    total = sum(visible.values())
    assert total + hidden == F(2, 3) + F(1, 5) + F(1, 7)

    # Small positive support and repeated marks exercise the ordered count factor.
    support = dict((y, visible[y]) for y in sorted(visible)[::47])
    layers = [exhaustive_coefficients(support, k) for k in range(4)]
    for k, table in enumerate(layers):
        assert sum(table.values()) == sum(support.values()) ** k
    targets = set().union(*(table.keys() for table in layers))
    targets.add(((9,), (), ()))
    for target in targets:
        assert prefix_coefficients(target, support, 2, 3) == [table[target] for table in layers]
    for k in range(8):
        a = float(total)
        b = float(hidden)
        direct = sum(exp(-a - b) * comb(k + j, j) * b**j / factorial(k + j) for j in range(32))
        assert isclose(direct, exp(-a) / factorial(k), rel_tol=1e-14)
    print(f"Checked {len(marks) * len(mixtures)} rational one-block masses "
          f"and {len(targets)} raw prefix targets across four counts.")


if __name__ == "__main__":
    verify()
