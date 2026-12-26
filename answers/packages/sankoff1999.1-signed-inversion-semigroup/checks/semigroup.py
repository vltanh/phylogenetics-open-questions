"""Exact finite kernels for circular signed reversals and their successor model."""

from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from json import dumps
from math import ceil, comb


def intervals(size):
    return tuple((left, right) for left in range(1, size + 1) for right in range(left, size + 1))


def invert(word, left, right):
    return word[:left - 1] + tuple(-v for v in reversed(word[left - 1:right])) + word[right:]


def invert_position(position, left, right):
    p = abs(position)
    return (left + right - p) * (-1 if position > 0 else 1) if left <= p <= right else position


def focal_projection(word, tags):
    positions = {abs(value): j if value > 0 else -j for j, value in enumerate(word, 1)}
    return tuple(positions[tag] for tag in tags)


def signed_tuples(size, count):
    return tuple(tuple(a * b for a, b in zip(pos, orientation, strict=True))
                 for pos in permutations(range(1, size + 1), count)
                 for orientation in product((1, -1), repeat=count))


class Kernel:
    def __init__(self, states, rows):
        self.states = tuple(states)
        self.index = {state: i for i, state in enumerate(self.states)}
        self.rows = tuple(tuple((self.index[child], Fraction(weight)) for child, weight in row)
                          for row in rows)

    def step(self, values):
        return tuple(sum(weight * values[j] for j, weight in row) for row in self.rows)

    def discrete(self, values, steps):
        if steps < 0:
            raise ValueError("Require a nonnegative reversal count")
        for _ in range(steps):
            values = self.step(values)
        return values

    def poisson(self, values, time, last=72):
        """Renormalized restriction to at most last events, with a TV tail bound."""
        time = Fraction(time)
        if last < 0 or time < 0 or time >= last + 2:
            raise ValueError("Require nonnegative time below the truncation denominator")
        term = normalizer = Fraction(1)
        weighted = list(map(Fraction, values))
        for k in range(1, last + 1):
            term *= time / k
            normalizer += term
            values = self.step(values)
            weighted = [old + term * y for old, y in zip(weighted, values, strict=True)]
        tail = term * time / (last + 1) / (1 - time / (last + 2))
        return tuple(x / normalizer for x in weighted), tail / normalizer


@lru_cache(maxsize=None)
def genome_kernel(size):
    words = signed_tuples(size, size)
    cuts = intervals(size)
    weight = Fraction(1, len(cuts))
    return Kernel(words, ([(invert(state, a, b), weight) for a, b in cuts] for state in words))


@lru_cache(maxsize=None)
def tagged_kernel(size, count):
    states = signed_tuples(size, count)
    cuts = intervals(size)
    weight = Fraction(1, len(cuts))
    return Kernel(states, ([(tuple(invert_position(x, a, b) for x in state), weight) for a, b in cuts]
                           for state in states))


def surrogate_kernel(size):
    states = tuple(value for k in range(1, size + 1) for value in (k, -k))
    rate = Fraction(1, comb(size + 1, 2))
    return Kernel(states, ([(g, 1 - size * rate if g == f else rate if g == -f else rate / 2)
                            for g in states] for f in states))


def position_matrix(size):
    """Number of intervals sending position i to j while reversing it."""
    depth = tuple(min(j, size + 1 - j) for j in range(1, size + 1))
    return tuple(tuple(min(a, b) for b in depth) for a in depth)


def continuous_tree(kernel, tree, leaves, root=None, last=72):
    """Prune bounded leaf factors on a tree. Integers are leaf labels.

    An internal node is a tuple of (branch duration, child) pairs.
    The error bound is in expected value for factors in [-1,1].
    """
    def visit(node):
        if isinstance(node, int):
            return tuple(map(Fraction, leaves[node])), Fraction(0)
        value = (Fraction(1),) * len(kernel.states)
        error = Fraction(0)
        for duration, child in node:
            below, child_error = visit(child)
            pushed, tail = kernel.poisson(below, duration, last)
            value = tuple(a * b for a, b in zip(value, pushed, strict=True))
            error += child_error + 2 * tail
        return value, error

    likelihood, error = visit(tree)
    answer = sum(likelihood) / len(likelihood) if root is None else likelihood[kernel.index[root]]
    return answer, error


def pattern_probability(size, tree, signed_successors, root_word=None, last=72):
    """One exact-state tree calculation using only the observed tagged genes."""
    tags = tuple(sorted({abs(x) for x in signed_successors}))
    if not tags or min(tags) < 1 or max(tags) > size:
        raise ValueError("Successor names must be signed numbers between 1 and size")
    kernel = tagged_kernel(size, len(tags))
    leaves = {i: tuple(int(state[tags.index(abs(label))] == (1 if label > 0 else -1))
                       for state in kernel.states) for i, label in enumerate(signed_successors)}
    root = None if root_word is None else focal_projection(tuple(root_word), tags)
    return continuous_tree(kernel, tree, leaves, root, last)


def stationary_error(size, time, last=72):
    """Certified conditional pair error against the calibrated two-rate and best JC kernels."""
    if size < 2:
        raise ValueError("Comparison needs at least two possible successor genes")
    lifted = tagged_kernel(size, 1)
    current = lifted.index[(1,)]
    sign = tuple(int(z[0] == 1) - int(z[0] == -1) for z in lifted.states)
    visible = tuple(int(abs(z[0]) == 1) for z in lifted.states)
    lifted_sign, sign_tail = lifted.poisson(sign, time, last)
    lifted_visible, visible_tail = lifted.poisson(visible, time, last)
    odd = lifted_sign[current]
    even = (size * lifted_visible[current] - 1) / (size - 1)

    model = surrogate_kernel(size)
    model_sign, model_tail = model.poisson(tuple(int(g == 1) - int(g == -1) for g in model.states), time, last)
    approximation = model_sign[model.index[1]]
    signed_error = (odd - approximation) / 2
    equal_input_error = Fraction(size - 1, 2 * size - 1) * (even - odd)
    error = sign_tail + model_tail + visible_tail * size / (size - 1)
    return signed_error, equal_input_error, error


def quartet_tree(split, pendant, inner):
    a, b, c, d = split
    return ((pendant[a], a), (pendant[b], b), (inner, ((pendant[c], c), (pendant[d], d))))


def quartet_score(kernel, tree, state_label, query, pair=(1, 2), last=72):
    a, _, c, d = query
    labels = tuple(state_label(state) for state in kernel.states)
    sign = tuple(1 if value > 0 else -1 for value in labels)
    contrast = tuple(s * (int(abs(label) == pair[0]) - int(abs(label) == pair[1]))
                     for s, label in zip(sign, labels, strict=True))

    def term(marked):
        selected = {a, marked}
        leaves = {i: contrast if i in selected else sign for i in range(4)}
        return continuous_tree(kernel, tree, leaves, last=last)

    u, error_u = term(c)
    v, error_v = term(d)
    return u - v, error_u + error_v


def decimal_value(scaled, digits):
    whole, part = divmod(abs(scaled), 10**digits)
    sign = "-" if scaled < 0 else ""
    return f"{sign}{whole}.{part:0{digits}d}"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--genome-size", type=int, default=4,
                        help="Genome size including the positive anchor gene")
    parser.add_argument("--time", nargs="+", type=Fraction, default=[Fraction(1), Fraction(12)])
    parser.add_argument("--truncation", type=int, default=72, help="Maximum number of Poisson events retained")
    args = parser.parse_args()
    results = []
    for time in args.time:
        signed, equal_input, error = stationary_error(args.genome_size - 1, time, args.truncation)
        digits = 16
        scale = 10**digits
        results.append({
            "time": str(time),
            "two_rate_tv": decimal_value(round(signed * scale), digits),
            "best_equal_input_tv": decimal_value(round(equal_input * scale), digits),
            "certified_absolute_error_per_entry": decimal_value(ceil(error * scale + Fraction(1, 2)), digits),
        })
    print(dumps(results, indent=2))
