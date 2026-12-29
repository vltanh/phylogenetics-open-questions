#!/usr/bin/env python3
"""Certified fixed-point JC/MSC likelihoods for general rational branch times.

No floating-point exponentials are trusted. Rational Taylor bounds enclose exp,
uniformization has a rigorous Poisson-tail bound, and all arithmetic rounds
outward. This optional evaluator is stable but has rate/time-dependent work;
the O(n^6) real-arithmetic theorem concerns the spectral evaluator.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
import json
from pathlib import Path

from pruning import Count, Node, add, exit_rate, leaf, moves, parse_tree, root_moment, states, validate_tree

Bounds = tuple[int, int]


class Arithmetic:
    def __init__(self, precision: int):
        self.scale = 10**precision
        self.tolerance = F(1, 10**(precision-6))
        self.steps = 0
        self.slices = 0

    def enclose(self, x: F) -> Bounds:
        return x.numerator*self.scale//x.denominator, -((-x.numerator*self.scale)//x.denominator)

    def add(self, a: Bounds, b: Bounds) -> Bounds:
        return a[0]+b[0], a[1]+b[1]

    def mul(self, a: Bounds, b: Bounds) -> Bounds:
        products = [x*y for x in a for y in b]
        return min(products)//self.scale, -((-max(products))//self.scale)

    def scalar(self, a: Bounds, q: F) -> Bounds:
        lo, hi = (a if q >= 0 else (a[1], a[0]))
        return lo*q.numerator//q.denominator, -((-hi*q.numerator)//q.denominator)

    def add_scaled(self, out: dict[Count, Bounds], s: Count, value: Bounds, q: F) -> None:
        out[s] = self.add(out.get(s, (0, 0)), self.scalar(value, q))

    def exp_negative(self, x: F) -> Bounds:
        if x < 0:
            raise ValueError('The exponential enclosure requires nonnegative x.')
        term = total = F(1)
        k = 0
        while True:
            nxt = term*x/(k+1)
            ratio = x/(k+2)
            if ratio < 1:
                tail = nxt/(1-ratio)
                if tail <= self.tolerance/100:
                    lower = self.enclose(1/(total+tail))[0]
                    upper = self.enclose(1/total)[1]
                    return lower, upper
            k += 1
            term = nxt
            total += term

    def stochastic_step(self, v: dict[Count, Bounds], c: F, r: F, lam: F) -> dict[Count, Bounds]:
        out = {}
        for s, x in v.items():
            self.add_scaled(out, s, x, 1-exit_rate(sum(s), c, r)/lam)
            for z, multiplicity in moves(s):
                self.add_scaled(out, z, x, c*multiplicity/lam)
        return out

    def edge_slice(self, v: dict[Count, Bounds], c: F, r: F, duration: F,
                   n: int, lam: F) -> dict[Count, Bounds]:
        self.slices += 1
        x = lam*duration
        weight = self.exp_negative(x)
        u = v
        out: dict[Count, Bounds] = {}
        k = 0
        while True:
            self.steps += 1
            for s, y in u.items():
                out[s] = self.add(out.get(s, (0, 0)), self.mul(weight, y))
            next_weight = self.scalar(weight, x/(k+1))
            ratio = x/(k+2)
            if ratio < 1:
                tail = F(next_weight[1], self.scale)/(1-ratio)
                if tail <= self.tolerance:
                    bound = -((-tail.numerator*self.scale)//tail.denominator)
                    return {s: (out.get(s, (0, 0))[0]-bound,
                                out.get(s, (0, 0))[1]+bound) for s in states(n)}
            u = self.stochastic_step(u, c, r, lam)
            weight = next_weight
            k += 1
            if k > 10000:
                raise ArithmeticError('Poisson tail failed to reach the requested precision.')

    def edge(self, v: dict[Count, Bounds], c: F, r: F, duration: F) -> dict[Count, Bounds]:
        if duration < 0:
            raise ValueError('Branch durations must be nonnegative.')
        if not v or duration == 0:
            return v
        n = max(map(sum, v))
        lam = exit_rate(n, c, r)
        if not lam:
            return v
        x = lam*duration
        slices = max(1, -((-x.numerator)//(8*x.denominator)))
        for _ in range(slices):
            v = self.edge_slice(v, c, r, duration/slices, n, lam)
        return v

    def convolution(self, a: dict[Count, Bounds], b: dict[Count, Bounds]) -> dict[Count, Bounds]:
        out = {}
        for s, x in a.items():
            for t, y in b.items():
                u = add(s, t)
                out[u] = self.add(out.get(u, (0, 0)), self.mul(x, y))
        return out


def likelihood_interval(tree: Node, pattern: tuple[int | None, ...], digits: int = 30):
    validate_tree(tree)
    if digits < 1 or len(pattern) != len(tree.taxa):
        raise ValueError('Provide positive precision and one character per taxon.')
    target = F(1, 10**digits)
    precision = digits+20
    while True:
        ar = Arithmetic(precision)
        obs = dict(zip(tree.taxa, pattern))
        def visit(node: Node, parent_age: F | None):
            if node.children:
                a, b = node.children
                v = ar.convolution(visit(a, node.age), visit(b, node.age))
            else:
                v = {s: ar.enclose(x) for s, x in leaf(obs[node.name]).items()}
            return ar.edge(v, node.c, node.r, parent_age-node.age) if parent_age is not None else v
        v = visit(tree, None)
        result = (0, 0)
        for s, x in v.items():
            result = ar.add(result, ar.scalar(x, root_moment(s, tree.c, tree.r)))
        lo, hi = max(F(0), F(result[0], ar.scale)), min(F(1), F(result[1], ar.scale))
        if lo > hi:
            raise ArithmeticError('Invalid outward interval; implementation invariant failed.')
        if hi-lo <= target:
            return lo, hi, {'fixed_point_digits': precision, 'uniformization_slices': ar.slices,
                            'poisson_terms': ar.steps, 'requested_width': str(target)}
        precision += 10


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path, help='JSON tree with ordinary rational times, not log(2) multiples')
    parser.add_argument('--pattern')
    parser.add_argument('--digits', type=int, default=30)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    obj = json.loads(args.input.read_text())
    tree = parse_tree(obj.get('tree', obj))
    pattern = args.pattern or obj.get('pattern')
    if pattern is None:
        parser.error('Provide --pattern or a pattern in the JSON input.')
    coded = tuple(None if x == '?' else 'ACGT'.index(x) for x in pattern.upper())
    lo, hi, work = likelihood_interval(tree, coded, args.digits)
    result = {'taxa': tree.taxa, 'pattern': pattern, 'time_unit': 'ordinary rational time',
              'lower': str(lo), 'upper': str(hi), 'width': str(hi-lo), 'certificate': work}
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
        print(f'Wrote {args.output}')
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
