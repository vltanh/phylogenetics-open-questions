#!/usr/bin/env python3
"""Exact arbitrary-taxon JC/MSC probabilities integrated over Yule waiting times.

The conditional evaluator is polynomial in the number of taxa. Symbolic prior
integration and enumeration of ranked topologies are finite but may be exponential.
All arithmetic in this module is rational. Rates c,r,beta must be positive.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

from pruning import Count, ZERO, Node, add, canonical, clean, exit_rate, generator, leaf, root_moment, validate_tree

Weights = tuple[F, ...]
ExpPoly = dict[Weights, F]
PolyVector = dict[Count, ExpPoly]


def poly_add_to(a: ExpPoly, b: ExpPoly, scale: F = F(1)) -> None:
    for w, x in b.items():
        y = a.get(w, F(0)) + scale*x
        if y:
            a[w] = y
        else:
            a.pop(w, None)


def poly_product(a: ExpPoly, b: ExpPoly) -> ExpPoly:
    out: ExpPoly = {}
    for u, x in a.items():
        for v, y in b.items():
            w = tuple(s+t for s, t in zip(u, v))
            out[w] = out.get(w, F(0)) + x*y
    return {w: x for w, x in out.items() if x}


def poly_power(a: ExpPoly, m: int) -> ExpPoly:
    if m < 0:
        raise ValueError('Site multiplicities must be nonnegative.')
    if not a:
        return {} if m else {(): F(1)}
    out = {tuple(F(0) for _ in next(iter(a))): F(1)}
    while m:
        if m % 2:
            out = poly_product(out, a)
        a = poly_product(a, a)
        m //= 2
    return out


def integrate(a: ExpPoly, gamma: tuple[F, ...]) -> F:
    if any(g <= 0 for g in gamma):
        raise ValueError('Waiting rates must be positive.')
    total = F(0)
    for w, coefficient in a.items():
        if len(w) != len(gamma) or any(x < 0 for x in w):
            raise ValueError('Invalid nonnegative exponent vector.')
        term = coefficient
        for g, x in zip(gamma, w):
            term *= g/(g+x)
        total += term
    return total


@lru_cache(None)
def spectral_kernel(s: Count, c: F, r: F) -> tuple[tuple[int, Count, F], ...]:
    """Exact coefficients of each exp(-lambda_k*t) in row s of exp(tQ)."""
    n = sum(s)
    out = []
    for k in range(n+1):
        v = {s: F(1)}
        for j in range(n+1):
            if j == k:
                continue
            lam = exit_rate(j, c, r)
            den = lam-exit_rate(k, c, r)
            g = generator(v, c, r)
            for z, x in v.items():
                g[z] = g.get(z, F(0)) + lam*x
            v = clean({z: x/den for z, x in g.items()})
        out.extend((k, z, x) for z, x in v.items())
    return tuple(out)


def symbolic_edge(v: PolyVector, c: F, r: F, mask: tuple[int, ...]) -> PolyVector:
    out: PolyVector = {}
    for s, polynomial in v.items():
        for k, z, coefficient in spectral_kernel(s, c, r):
            delta = tuple(exit_rate(k, c, r)*b for b in mask)
            shifted = {tuple(x+y for x, y in zip(w, delta)): coefficient*a
                       for w, a in polynomial.items()}
            poly_add_to(out.setdefault(z, {}), shifted)
    return {s: p for s, p in out.items() if p}


def symbolic_convolution(a: PolyVector, b: PolyVector) -> PolyVector:
    out: PolyVector = {}
    for s, p in a.items():
        for t, q in b.items():
            poly_add_to(out.setdefault(add(s, t), {}), poly_product(p, q))
    return {s: p for s, p in out.items() if p}


def site_polynomial(tree: Node, pattern: tuple[int | None, ...]) -> ExpPoly:
    """Ages here are event ranks 0,...,n-1, not calendar times.

    Internal ranks must be distinct and each parent older than its children.
    U_j is the wait with n-j+1 active populations; a rank b to rank a edge
    spans U_{b+1},...,U_a. Population-specific fixed c,r are allowed.
    """
    validate_tree(tree)
    n = len(tree.taxa)
    if len(pattern) != n:
        raise ValueError('Pattern length does not match the tree.')
    ranks = []
    def validate(node: Node) -> None:
        if node.children:
            if node.age.denominator != 1:
                raise ValueError('Prior mode uses integer internal event ranks.')
            ranks.append(int(node.age))
            for ch in node.children:
                validate(ch)
    validate(tree)
    if sorted(ranks) != list(range(1, n)):
        raise ValueError('Internal event ranks must be exactly 1,...,n-1.')
    obs = dict(zip(tree.taxa, pattern))
    zero = (F(0),)*(n-1)
    def visit(node: Node, parent_rank: int | None) -> PolyVector:
        if node.children:
            a, b = node.children
            v = symbolic_convolution(visit(a, int(node.age)), visit(b, int(node.age)))
        else:
            v = {s: {zero: x} for s, x in leaf(obs[node.name]).items()}
        if parent_rank is not None:
            mask = tuple(int(int(node.age) <= j < parent_rank) for j in range(n-1))
            v = symbolic_edge(v, node.c, node.r, mask)
        return v
    v = visit(tree, None)
    out: ExpPoly = {}
    for s, p in v.items():
        poly_add_to(out, p, root_moment(s, tree.c, tree.r))
    return out


def prior_probability(tree: Node, pattern: tuple[int | None, ...], beta: F = F(1)) -> F:
    n = len(tree.taxa)
    return integrate(site_polynomial(tree, pattern), tuple(beta*k for k in range(n, 1, -1)))


def shape_key(tree: Node) -> str:
    if not tree.children:
        return tree.name
    return '('+','.join(sorted(shape_key(ch) for ch in tree.children))+')'


def ranked_histories(taxa: tuple[str, ...], c: F = F(1), r: F = F(1)):
    """Each labeled nonplanar ranked history once, with equal Yule weight."""
    if not taxa or len(set(taxa)) != len(taxa):
        raise ValueError('Provide distinct taxa.')
    if c <= 0 or r <= 0:
        raise ValueError('Coalescence and JC decay rates must be positive.')
    active = tuple(Node(name, F(0), c, r) for name in taxa)
    def extend(nodes: tuple[Node, ...], rank: int):
        if len(nodes) == 1:
            yield nodes[0]
            return
        for i, j in combinations(range(len(nodes)), 2):
            a, b = sorted((nodes[i], nodes[j]), key=shape_key)
            parent = Node('', F(rank), c, r, (a, b))
            rest = tuple(nodes[k] for k in range(len(nodes)) if k not in (i, j))
            yield from extend(tuple(sorted(rest+(parent,), key=shape_key)), rank+1)
    yield from extend(active, 1)


def posterior(taxa: tuple[str, ...], patterns: dict[tuple[int, ...], int], beta: F,
              c: F, r: F, mode: str = 'lily') -> dict[str, F]:
    """Full rooted-topology posterior for a finite independent-site model.

    lily: average site probabilities over rankings and ages conditional on the
      unranked topology, then multiply those averages (published convention).
    shared: multiply conditional site probabilities first, integrate common
      ages, then average rankings (ordinary shared-species-age evidence).
    Both use the Yule mass induced by equiprobable ranked labeled histories.
    """
    if mode not in ('lily', 'shared'):
        raise ValueError('Mode must be lily or shared.')
    n = len(taxa)
    gamma = tuple(beta*k for k in range(n, 1, -1))
    if not patterns or any(len(p) != n or m < 0 for p, m in patterns.items()):
        raise ValueError('Provide nonnegative site counts of the correct length.')
    count: Counter[str] = Counter()
    evidence: dict[str, F] = {}
    totals: dict[str, dict[tuple[int, ...], F]] = {}
    for tree in ranked_histories(taxa, c, r):
        key = shape_key(tree)
        count[key] += 1
        # Observations are supplied in taxa order, while pruning visits tree order.
        polys = {}
        for p in patterns:
            by_taxon = dict(zip(taxa, p))
            polys[p] = site_polynomial(tree, tuple(by_taxon[x] for x in tree.taxa))
        if mode == 'shared':
            joint = {(F(0),)*(n-1): F(1)}
            for p, m in patterns.items():
                joint = poly_product(joint, poly_power(polys[p], m))
            evidence[key] = evidence.get(key, F(0)) + integrate(joint, gamma)
        else:
            sums = totals.setdefault(key, {})
            for p, polynomial in polys.items():
                sums[p] = sums.get(p, F(0)) + integrate(polynomial, gamma)
    if mode == 'lily':
        for key, multiplicity in count.items():
            score = F(multiplicity)
            for p, m in patterns.items():
                score *= (totals[key][p]/multiplicity)**m
            evidence[key] = score
    norm = sum(evidence.values(), F(0))
    if norm <= 0:
        raise ValueError('The supplied data have zero model evidence.')
    return {key: value/norm for key, value in sorted(evidence.items())}


def main() -> None:
    from pruning import parse_tree
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('--pattern')
    parser.add_argument('--posterior', choices=('lily', 'shared'))
    parser.add_argument('--all', action='store_true', help='Full prior-marginal table on the specified ranked topology')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    obj = json.loads(args.input.read_text())
    beta = F(str(obj.get('beta', 1)))
    if beta <= 0:
        parser.error('beta must be positive.')
    if args.posterior:
        taxa = tuple(obj['taxa'])
        patterns = {tuple('ACGT'.index(x) for x in p): int(m) for p, m in obj['patterns'].items()}
        result = posterior(taxa, patterns, beta, F(str(obj.get('c', 1))), F(str(obj.get('r', 1))), args.posterior)
        result = {'mode': args.posterior, 'taxa': taxa, 'topologies': len(result),
                  'sum': str(sum(result.values(), F(0))), 'posterior': {k: str(x) for k, x in result.items()}}
    else:
        tree = parse_tree(obj.get('tree', obj))
        if args.all:
            cache = {}
            table = {}
            for p in product(range(4), repeat=len(tree.taxa)):
                q = canonical(p)
                if q not in cache:
                    cache[q] = prior_probability(tree, q, beta)
                table[''.join('ACGT'[x] for x in p)] = cache[q]
            result = {'taxa': tree.taxa, 'patterns': len(table), 'sum': str(sum(table.values(), F(0))),
                      'probabilities': {p: str(x) for p, x in table.items()}}
        else:
            p = args.pattern or obj.get('pattern')
            if p is None:
                parser.error('Provide --pattern, --all, or --posterior.')
            coded = tuple(None if x == '?' else 'ACGT'.index(x) for x in p.upper())
            polynomial = site_polynomial(tree, coded)
            value = integrate(polynomial, tuple(beta*k for k in range(len(tree.taxa), 1, -1)))
            result = {'taxa': tree.taxa, 'pattern': p, 'exponential_terms': len(polynomial), 'probability': str(value)}
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
        print(f'Wrote {args.output}')
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
