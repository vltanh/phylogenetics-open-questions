#!/usr/bin/env python3
"""Exact four-state JC69/MSC likelihoods without enumerating gene trees.

Exact mode uses rational c,r and durations that are integer multiples of log(2),
with integral exit exponents. General real times are supported by the separately
validated fixed-point interval implementation in intervals.py.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import comb
from pathlib import Path

Count = tuple[int, int, int]
ZERO = (0, 0, 0)


def add(a: Count, b: Count) -> Count:
    return tuple(x + y for x, y in zip(a, b))


@lru_cache(None)
def states(n: int) -> tuple[Count, ...]:
    return tuple((a, b, k-a-b) for k in range(n+1)
                 for a in range(k+1) for b in range(k-a+1))


@lru_cache(None)
def moves(s: Count) -> tuple[tuple[Count, int], ...]:
    out = []
    for i in range(3):
        if s[i] >= 2:
            z = list(s)
            z[i] -= 2
            out.append((tuple(z), comb(s[i], 2)))
    for i in range(3):
        for j in range(i+1, 3):
            if s[i] and s[j]:
                z = list(s)
                z[i] -= 1
                z[j] -= 1
                z[((i+1) ^ (j+1))-1] += 1
                out.append((tuple(z), s[i]*s[j]))
    return tuple(out)


def exit_rate(k: int, c: F, r: F) -> F:
    return c*comb(k, 2) + r*k


def clean(v: dict[Count, F]) -> dict[Count, F]:
    return {s: x for s, x in v.items() if x}


def generator(v: dict[Count, F], c: F, r: F) -> dict[Count, F]:
    """Coefficient orientation: a source state's mass moves to lower counts."""
    out: dict[Count, F] = {}
    for s, x in v.items():
        out[s] = out.get(s, F(0)) - exit_rate(sum(s), c, r)*x
        for z, m in moves(s):
            out[z] = out.get(z, F(0)) + c*m*x
    return clean(out)


def convolution(a: dict[Count, F], b: dict[Count, F]) -> dict[Count, F]:
    out: dict[Count, F] = {}
    for s, x in a.items():
        for t, y in b.items():
            u = add(s, t)
            out[u] = out.get(u, F(0)) + x*y
    return clean(out)


def walsh(g: int, x: int) -> int:
    return 1 if (g & x).bit_count() % 2 == 0 else -1


def leaf(x: int | None) -> dict[Count, F]:
    if x is None:
        return {ZERO: F(1)}
    return {ZERO: F(1, 4), (1, 0, 0): F(walsh(1, x), 4),
            (0, 1, 0): F(walsh(2, x), 4), (0, 0, 1): F(walsh(3, x), 4)}


@lru_cache(None)
def root_moment(s: Count, c: F, r: F) -> F:
    if s == ZERO:
        return F(1)
    return sum((c*m*root_moment(z, c, r) for z, m in moves(s)), F(0))/exit_rate(sum(s), c, r)


@lru_cache(None)
def newton_coefficients(n: int, c: F, r: F, duration: F) -> tuple[F, ...]:
    """Interpolate exp(t*x) at x=-lambda_k, t=duration*log(2)."""
    nodes = [-exit_rate(k, c, r) for k in range(n+1)]
    exponents = [-x*duration for x in nodes]
    if any(x.denominator != 1 or x < 0 for x in exponents):
        raise ValueError('Exact mode requires nonnegative integral lambda_k * duration; use interval mode for general rational times.')
    dd = [F(1, 2**int(x)) for x in exponents]
    for order in range(1, n+1):
        for i in range(n, order-1, -1):
            dd[i] = (dd[i]-dd[i-1])/(nodes[i]-nodes[i-order])
    return tuple(dd)


def edge(v: dict[Count, F], c: F, r: F, duration: F) -> dict[Count, F]:
    if not v or duration == 0:
        return dict(v)
    n = max(map(sum, v))
    dd = newton_coefficients(n, c, r, duration)
    u = {s: dd[n]*x for s, x in v.items()}
    for i in range(n-1, -1, -1):
        lam = exit_rate(i, c, r)
        g = generator(u, c, r)
        for s, x in u.items():
            g[s] = g.get(s, F(0)) + lam*x
        for s, x in v.items():
            g[s] = g.get(s, F(0)) + dd[i]*x
        u = clean(g)
    return u


@dataclass(frozen=True)
class Node:
    name: str
    age: F
    c: F = F(1)
    r: F = F(1)
    children: tuple['Node', ...] = ()

    @property
    def taxa(self) -> tuple[str, ...]:
        return tuple(t for ch in self.children for t in ch.taxa) if self.children else (self.name,)


def parse_tree(obj: dict) -> Node:
    ch = tuple(parse_tree(x) for x in obj.get('children', []))
    node = Node(str(obj.get('name', '')), F(str(obj.get('age', 0))),
                F(str(obj.get('c', 1))), F(str(obj.get('r', 1))), ch)
    if node.c <= 0 or node.r <= 0:
        raise ValueError('All coalescence and JC decay rates must be positive.')
    if ch:
        if len(ch) != 2 or any(x.age >= node.age for x in ch):
            raise ValueError('Internal nodes require two children of strictly smaller age.')
    elif node.age != 0 or not node.name:
        raise ValueError('Leaves require a name and age zero.')
    if len(set(node.taxa)) != len(node.taxa):
        raise ValueError('Leaf names must be unique.')
    return node


def validate_tree(tree: Node) -> None:
    if tree.c <= 0 or tree.r <= 0:
        raise ValueError('All coalescence and JC decay rates must be positive.')
    if tree.children:
        if len(tree.children) != 2 or any(x.age >= tree.age for x in tree.children):
            raise ValueError('Internal nodes require two children of strictly smaller age.')
        for child in tree.children:
            validate_tree(child)
    elif tree.age != 0 or not tree.name:
        raise ValueError('Leaves require a name and age zero.')
    if len(set(tree.taxa)) != len(tree.taxa):
        raise ValueError('Leaf names must be unique.')


def likelihood(tree: Node, pattern: tuple[int | None, ...]) -> F:
    validate_tree(tree)
    if len(pattern) != len(tree.taxa):
        raise ValueError('The pattern must contain one character per leaf.')
    obs = dict(zip(tree.taxa, pattern))

    def visit(node: Node, parent_age: F | None) -> dict[Count, F]:
        if node.children:
            a, b = node.children
            p = convolution(visit(a, node.age), visit(b, node.age))
        else:
            p = leaf(obs[node.name])
        return edge(p, node.c, node.r, parent_age-node.age) if parent_age is not None else p

    p = visit(tree, None)
    return sum((x*root_moment(s, tree.c, tree.r) for s, x in p.items()), F(0))


def canonical(pattern: tuple[int, ...]) -> tuple[int, ...]:
    """JC69 is invariant under a common permutation of the four nucleotides."""
    names: dict[int, int] = {}
    return tuple(names.setdefault(x, len(names)) for x in pattern)


def full_table(tree: Node) -> dict[str, F]:
    cache: dict[tuple[int, ...], F] = {}
    out = {}
    for p in product(range(4), repeat=len(tree.taxa)):
        q = canonical(p)
        if q not in cache:
            cache[q] = likelihood(tree, q)
        out[''.join('ACGT'[x] for x in p)] = cache[q]
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path, help='JSON tree; ages are multiples of log(2) in exact mode')
    parser.add_argument('--pattern', help='One pattern in tree leaf order; ACGT or ? for missing')
    parser.add_argument('--all', action='store_true', help='Write the full 4^n table (exponential output size)')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    obj = json.loads(args.input.read_text())
    tree = parse_tree(obj.get('tree', obj))
    if args.all:
        table = full_table(tree)
        result = {'taxa': tree.taxa, 'time_unit': 'log(2)',
                  'patterns': len(table), 'sum': str(sum(table.values(), F(0))),
                  'probabilities': {k: str(v) for k, v in table.items()}}
    else:
        pattern = args.pattern or obj.get('pattern')
        if pattern is None:
            parser.error('Provide --pattern or --all.')
        coded = tuple(None if x == '?' else 'ACGT'.index(x) for x in pattern.upper())
        result = {'taxa': tree.taxa, 'pattern': pattern, 'time_unit': 'log(2)',
                  'probability': str(likelihood(tree, coded))}
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
        print(f'Wrote {args.output}')
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
