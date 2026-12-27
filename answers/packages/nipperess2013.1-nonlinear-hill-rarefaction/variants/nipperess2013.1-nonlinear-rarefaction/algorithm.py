#!/usr/bin/env python3
"""Exact count convolution and high-precision nonlinear q=1 rarefaction moments.

No third-party dependencies. Fraction-valued product calculations are exact.
Nonlinear moments use numerical Decimal exp/log and arithmetic at the requested
precision; they are not certified interval computations. Run this file for the
three-individual example, or supply a JSON tree filename as its argument.
"""
from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction
from math import comb
from typing import Callable, Optional
import json
import sys


@dataclass(frozen=True)
class Tree:
    length: Fraction
    count: int = 0
    left: Optional['Tree'] = None
    right: Optional['Tree'] = None

    def __post_init__(self):
        if self.length < 0 or self.count < 0:
            raise ValueError('Lengths and observation counts must be nonnegative.')
        if (self.left is None) != (self.right is None):
            raise ValueError('A fork must have two children.')
        if self.left is not None and self.count:
            raise ValueError('Encode internal marks as a zero-length child tip.')

    @property
    def population(self):
        return self.count if self.left is None else self.left.population + self.right.population

    def depths(self, above=Fraction(0)):
        depth = above + self.length
        if self.left is None:
            return [depth]
        return self.left.depths(depth) + self.right.depths(depth)


def from_json(data):
    """Adapt a length tree for q=1, preserving root-to-observation lengths.

    Unmarked unary edges are collapsed; binary refinements have length zero.
    Generic factors supplied to partition are evaluated on this resulting
    representation, so arbitrary node-dependent products need not be preserved
    by this adapter.
    """
    length = Fraction(str(data.get('length', 0)))
    children = [from_json(x) for x in data.get('children', [])]
    count = int(data.get('count', 0))
    if length < 0 or count < 0:
        raise ValueError('Lengths and observation counts must be nonnegative.')
    if not children:
        return Tree(length, count)
    if count:
        children.append(Tree(Fraction(0), count))
    if len(children) == 1:
        child = children[0]
        return Tree(length + child.length, child.count, child.left, child.right)
    while len(children) > 2:
        a, b = children.pop(), children.pop()
        children.append(Tree(Fraction(0), 0, a, b))
    return Tree(length, 0, children[0], children[1])


def partition(tree: Tree, m: int, factor: Callable):
    """Return weighted subset counts for k=0,...,min(m,N) in O(V m^2).

    factor(node,k) can return Fraction for exact rational arithmetic or Decimal.
    The local factor may depend on the target rarefaction depth m.
    """
    if m < 0:
        raise ValueError('Negative rarefaction depth.')
    def visit(node):
        # Return population with the array, so subtree sizes are computed once.
        if node.left is None:
            cap = min(m, node.count)
            row, coefficient = [], 1
            for k in range(cap + 1):
                row.append(coefficient * factor(node, k))
                if k < cap:
                    coefficient = coefficient * (node.count-k) // (k+1)
            return node.count, row
        na, a = visit(node.left)
        nb, b = visit(node.right)
        out = []
        for k in range(min(m, na+nb) + 1):
            total = sum((a[i] * b[k-i]
                         for i in range(max(0, k-len(b)+1), min(k, len(a)-1)+1)), 0)
            out.append(factor(node, k) * total)
        return na+nb, out
    return visit(tree)[1]


def dec(x):
    if isinstance(x, Fraction):
        return Decimal(x.numerator) / Decimal(x.denominator)
    return Decimal(str(x))


def moments(tree: Tree, m: int, orders=(1, 2), precision=60):
    """Moments of REALIZED total q=1 PD; reject a random nonclock normalizer."""
    n = tree.population
    if not 1 <= m <= n:
        raise ValueError('Require 1 <= rarefaction depth <= observed population.')
    heights = tree.depths()
    if not heights or heights[0] <= 0 or any(h != heights[0] for h in heights):
        raise ValueError('Order-one specialization requires a clock tree with positive depth.')
    with localcontext() as ctx:
        ctx.prec = precision
        height, target = dec(heights[0]), Decimal(m)
        def entropy(node, k):
            if k == 0:
                return Decimal(0)
            p = Decimal(k) / target
            return -dec(node.length) * p * p.ln() / height
        out = {}
        for order in orders:
            s = dec(order)
            coeff = partition(tree, m, lambda node,k: (s * entropy(node,k)).exp())[m]
            out[str(order)] = +(s * height.ln()).exp() * coeff / Decimal(comb(n,m))
        return out


def mean_variance(tree, m, precision=60):
    with localcontext() as ctx:
        ctx.prec = precision
        raw = moments(tree, m, (1,2), precision)
        return raw['1'], +(raw['2'] - raw['1'] ** 2)


def example():
    return Tree(Fraction(0), 0, Tree(Fraction(1), 2), Tree(Fraction(1), 1))


if __name__ == '__main__':
    if len(sys.argv) > 1:
        with open(sys.argv[1]) as f:
            data = json.load(f)
        tree = from_json(data['tree'])
        depth = int(data['depth'])
    else:
        tree, depth = example(), 2
    mean, var = mean_variance(tree, depth)
    print(json.dumps({'population': tree.population, 'depth': depth,
                      'mean': str(mean), 'variance': str(var)}, indent=2))
