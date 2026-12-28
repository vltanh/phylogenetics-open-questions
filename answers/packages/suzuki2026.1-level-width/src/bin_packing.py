"""Reduce unary scheduling on identical bins to binary support level minimization."""

from dataclasses import dataclass
from itertools import product


@dataclass
class Reduction:
    weights: tuple
    bins: int
    arcs: frozenset
    choices: tuple
    switches: tuple
    gates: tuple
    first: tuple
    tokens: tuple

    def support(self, options):
        """An incoming pair retains the first arc, the second arc, or both."""
        arcs = set(self.arcs)
        for pair, value in zip(self.choices, options, strict=True):
            if value not in (0, 1, 2):
                raise ValueError("Unknown choice")
            if value != 2:
                arcs.remove(pair[1 - value])
        return arcs

    def lift(self, assignment):
        """Choose a unique incoming arc for each switch and each private triangle."""
        options = [0] * len(self.choices)
        for (left, right), b in zip(self.switches, assignment, strict=True):
            if b not in range(self.bins):
                raise ValueError("Assignment outside the bin set")
            if b:
                options[left[b-1]] = options[right[b-1]] = 1
        return self.support(options)

    def trace(self, support, side=0):
        """Follow retained inputs from the output, preferring the accumulated stream."""
        assignment = []
        for selectors in self.switches:
            b = 0
            for j, k in enumerate(selectors[side], start=1):
                a, c = self.choices[k]
                if a not in support:
                    if c not in support:
                        raise ValueError("An unserved selector has no origin")
                    b = j
            assignment.append(b)
        return tuple(assignment)

    def load(self, assignment):
        costs = [0] * self.bins
        for x, b in zip(self.weights, assignment, strict=True):
            costs[b] += x
        return max(costs)


def construct(weights, bins):
    """Assign vertex identifiers in a topological order of cutwidth at most 2k+4."""
    weights = tuple(weights)
    if not weights or bins < 2 or any(type(x) is not int or x <= 0 for x in weights):
        raise ValueError("Use at least two bins and a nonempty list of positive integral sizes")
    arcs = set()
    choices, switches, tokens, first = [], [], [], []
    count = 0

    def node(*parents):
        nonlocal count
        v = count
        count += 1
        arcs.update((u, v) for u in parents)
        return v

    def selector(u, v):
        z = node(u, v)
        choices.append(((u, z), (v, z)))
        return z

    def unit(source):
        fork = node(source)
        ends = []
        for _ in range(2):
            p = node(fork)
            q = node(p)
            node(q)
            ends.append(selector(p, q))
        return node(*ends)

    spine = [node()]
    for _ in range(bins - 2):
        spine.append(node(spine[-1]))
    gates = [node(p) for p in spine] + [node(spine[-1])]
    rails = [gates.copy(), gates.copy()]
    for j, weight in enumerate(weights):
        pair = []
        ends = []
        charged = []
        for side, line in enumerate(rails):
            indices = []
            current = None
            for b, tail in enumerate(line):
                line[b] = port = node(tail)
                if j == 0 and side == 0:
                    first.append(port)
                if b == 0:
                    current = port
                    continue
                indices.append(len(choices))
                current = selector(current, port)
                if b + 1 < bins:
                    current = node(current)
                    node(current)
            pair.append(tuple(indices))
            if side == 0:
                for _ in range(weight-1):
                    current = unit(current)
                    charged.append(current)
            ends.append(current)
        switches.append(tuple(pair))
        final = node(*ends)
        node(final)
        tokens.append(tuple(charged + [final]))
    for line in rails:
        for tail in line:
            node(tail)
    return Reduction(weights, bins, frozenset(arcs), tuple(choices), tuple(switches),
                     tuple(gates), tuple(first), tuple(tokens))


def assignments(instance):
    return product(range(instance.bins), repeat=len(instance.weights))
