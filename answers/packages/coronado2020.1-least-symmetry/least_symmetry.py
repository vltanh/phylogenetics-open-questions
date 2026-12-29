"""Exact minimum automorphism order among minimum-Colless binary shapes.

Integer arithmetic only. The scalar Colless minimum and sparse split enumeration
are credited prior results. Three retained shapes, rather than one or two, are
needed because an equal-child root pays an extra symmetry vertex.
"""
from dataclasses import dataclass
from collections import Counter
from itertools import combinations_with_replacement
from functools import cache
from math import comb
import argparse
import json

@cache
def minimum_colless(n):
    if n < 1:
        raise ValueError('n must be positive')
    if n == 1:
        return 0
    return minimum_colless(n // 2) + minimum_colless((n + 1) // 2) + n % 2


def optimal_splits(n):
    """Published admissible root splits, via the credited mark-split generator.

    This is the sparse generator of the earlier repository package
    fischer2023-balance.21-colless-minimizer-count, translated from offsets to
    leaf counts. It is independently checked against the scalar equality.
    """
    if n < 2:
        return ()
    power = 1 << (n.bit_length() - 1)
    if n == power:
        return ((n // 2, n // 2),)
    offset, half = n - power, power // 2
    pairs = []
    if offset <= half:
        pairs.append((half, half + offset))
    remaining, left = offset, 0
    while remaining > 1:
        base = 1 << ((remaining - 1).bit_length() - 1)
        increase = remaining - base
        left += increase
        right = offset - left
        if right <= half:
            pairs.append((half + left, half + right))
        remaining = base - increase
    return tuple(pairs)

@dataclass(frozen=True)
class Node:
    leaves: int
    symmetries: int
    left: int | None = None
    right: int | None = None

class Optimizer:
    """Retain up to three distinct best shapes at each leaf count.

    Integer identifiers encode actual canonical unordered shapes. A shape's
    identifier is local to this instance. No full shape enumeration is used.
    """
    def __init__(self, n, retain=3):
        if n < 1 or retain < 1:
            raise ValueError('positive n and retain required')
        self.nodes = [Node(1, 0)]
        self.best = [[], [0]]
        self.candidate_pairs = 0
        for size in range(2, n + 1):
            top = []
            for a, b in optimal_splits(size):
                pairs = (combinations_with_replacement(self.best[a], 2)
                         if a == b else
                         ((u, v) for u in self.best[a] for v in self.best[b]))
                for u, v in pairs:
                    u, v = min(u, v), max(u, v)
                    cost = self.nodes[u].symmetries + self.nodes[v].symmetries + (u == v)
                    self.candidate_pairs += 1
                    candidate = (cost, u, v)
                    # At most retain+1 elements. With retain=3 this is constant work.
                    top.append(candidate)
                    top.sort()
                    if len(top) > retain:
                        top.pop()
            ids = []
            for cost, u, v in top:
                ids.append(len(self.nodes))
                self.nodes.append(Node(size, cost, u, v))
            self.best.append(ids)

    def minimum(self, n):
        return self.nodes[self.best[n][0]].symmetries

    def first_scores(self, n):
        return [self.nodes[i].symmetries for i in self.best[n]]

    def newick(self, node):
        # Emit each token once: no repeated concatenation of subtree strings.
        tokens, pending = [], [node]
        while pending:
            item = pending.pop()
            if isinstance(item, str):
                tokens.append(item)
                continue
            tree = self.nodes[item]
            if tree.left is None:
                tokens.append('x')
            else:
                pending.extend((')', tree.right, ',', tree.left, '('))
        return ''.join(tokens)


def spectra(n):
    """Full integer symmetry distribution for each minimum-Colless size class.

    Result[n][s] counts unordered shapes with exactly s symmetry vertices.
    This exact routine has polynomially many scalar states; integer magnitudes
    and bit-complexity are not hidden in its arithmetic-operation description.
    """
    values = [Counter() for _ in range(n + 1)]
    if n:
        values[1][0] = 1
    for size in range(2, n + 1):
        result = values[size]
        for a, b in optimal_splits(size):
            if a != b:
                for x, vx in values[a].items():
                    for y, vy in values[b].items():
                        result[x + y] += vx * vy
            else:
                entries = sorted(values[a].items())
                for i, (x, vx) in enumerate(entries):
                    result[2*x + 1] += vx             # identical children
                    result[2*x] += comb(vx, 2)       # different shapes, same score
                    for y, vy in entries[i + 1:]:
                        result[x + y] += vx * vy
        values[size] = +result
    return values


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('--spectrum', action='store_true')
    parser.add_argument('--trees', action='store_true')
    args = parser.parse_args()
    opt = Optimizer(args.n)
    output = {'leaves': args.n, 'minimum_colless': minimum_colless(args.n),
              'minimum_symmetry_vertices': opt.minimum(args.n),
              'minimum_automorphism_order': f'2^{opt.minimum(args.n)}',
              'first_up_to_three_symmetry_scores': opt.first_scores(args.n),
              'stored_shapes': len(opt.nodes), 'candidate_pairs': opt.candidate_pairs}
    if args.spectrum:
        spectrum = spectra(args.n)[args.n]
        output['symmetry_distribution'] = dict(sorted(spectrum.items()))
        output['number_of_minimum_symmetry_shapes'] = spectrum[min(spectrum)]
    if args.trees:
        output['representatives_newick'] = [opt.newick(i) + ';' for i in opt.best[args.n]]
    print(json.dumps(output, indent=2))

if __name__ == '__main__':
    main()
