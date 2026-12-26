"""Exact posterior support for independent bootstrap epochs on small trees."""

import argparse
import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
from random import Random


@dataclass(frozen=True)
class Tree:
    name: str
    edges: tuple
    leaves: tuple
    beta_shapes: tuple
    prior_weight: F

    def __post_init__(self):
        if not self.edges or not self.leaves or len(set(self.leaves)) != len(self.leaves):
            raise ValueError("supply a nonempty tree and distinct ordered leaf labels")
        if len(self.beta_shapes) != len(self.edges):
            raise ValueError("supply a pair of beta shapes for each edge")
        if self.prior_weight <= 0 or any(a <= 0 or b <= 0 for a, b in self.beta_shapes):
            raise ValueError("prior weight and beta shapes must be positive")
        nodes = {v for e in self.edges for v in e}
        graph = {v: [] for v in nodes}
        for u, v in self.edges:
            graph[u].append(v)
            graph[v].append(u)
        if set(self.leaves) != {v for v, neighbors in graph.items() if len(neighbors) == 1}:
            raise ValueError("ordered labels must list precisely the terminal vertices")
        pending = [self.leaves[0]]
        seen = set()
        while pending:
            v = pending.pop()
            if v not in seen:
                seen.add(v)
                pending.extend(graph[v])
        if len(self.edges) + 1 != len(nodes) or len(seen) != len(nodes):
            raise ValueError("edges must form a connected acyclic graph")


def copy_factor(tree, pattern, pi):
    """Degree-one coefficient in each variable from copied components."""
    vertices = {v for edge in tree.edges for v in edge}
    coefficients = {}
    for mask in product((0, 1), repeat=len(tree.edges)):
        parents = {v: v for v in vertices}

        def root(v):
            while parents[v] != v:
                v = parents[v]
            return v

        for linked, (a, b) in zip(mask, tree.edges):
            if linked:
                parents[root(b)] = root(a)
        components = {}
        for leaf, value in zip(tree.leaves, pattern):
            component = root(leaf)
            if component in components and components[component] != value:
                break
            components[component] = value
        else:
            coefficients[mask] = prod((pi[v] for v in components.values()), start=F(1))
    return coefficients


def multiply(poly, factor):
    coefficients = defaultdict(F)
    for index, weight in poly.items():
        for mask, likelihood in factor.items():
            coefficients[tuple(i+j for i, j in zip(index, mask))] += weight * likelihood
    return dict(coefficients)


def divide_site(poly, factor, m):
    """Divide a size-m product by a known single-site factor."""
    e = len(next(iter(factor)))
    zero = (0,) * e
    constant = factor[zero]
    nonconstant = [(mask, value) for mask, value in factor.items() if mask != zero]
    quotient = {}
    for index in product(range(m), repeat=e):
        value = poly.get(index, F(0))
        for mask, weight in nonconstant:
            predecessor = tuple(i-j for i, j in zip(index, mask))
            value -= weight * quotient.get(predecessor, F(0))
        if value:
            if value < 0:
                raise ValueError("site factor must divide the given product")
            quotient[index] = value / constant
    return quotient


def build_product(factors, counts):
    first_factor = next(iter(factors.values()))
    edge_count = len(next(iter(first_factor)))
    answer = {(0,) * edge_count: F(1)}
    for pattern, count in counts.items():
        for _ in range(count):
            answer = multiply(answer, factors[pattern])
    return answer


def rising(a, n):
    return prod((a+j for j in range(n)), start=F(1))


def beta_weights(a, b, m):
    result = [rising(b, m) / rising(a+b, m)]
    for c in range(m):
        result.append(result[-1] * (a+c) / (b+m-c-1))
    return tuple(result)


def mixture(tree, coefficients, m):
    """Unnormalized exact posterior weights for this tree and copy counts."""
    factors = [beta_weights(a, b, m) for a, b in tree.beta_shapes]
    return {
        c: tree.prior_weight * weight * prod(factors[e][k] for e, k in enumerate(c))
        for c, weight in coefficients.items()
    }


class BootstrapCache:
    def __init__(self, trees, pi, counts, allowed_patterns):
        self.trees = trees
        self.counts = Counter(counts)
        self.m = self.counts.total()
        self.site_factors = [
            {pattern: copy_factor(tree, pattern, pi) for pattern in set(allowed_patterns)}
            for tree in trees
        ]
        self.products = [build_product(factors, self.counts) for factors in self.site_factors]

    def replace_multiset(self, new_counts):
        new_counts = Counter(new_counts)
        if new_counts.total() != self.m:
            raise ValueError("new epoch must have the same number of sites")
        surplus = list((self.counts - new_counts).elements())
        deficit = list((new_counts - self.counts).elements())
        for x, y in zip(surplus, deficit):
            for j, factors in enumerate(self.site_factors):
                quotient = divide_site(self.products[j], factors[x], self.m)
                self.products[j] = multiply(quotient, factors[y])
        self.counts = new_counts
        return len(surplus)

    def support(self):
        totals = [sum(mixture(t, c, self.m).values()) for t, c in zip(self.trees, self.products)]
        denominator = sum(totals)
        return tuple(total / denominator for total in totals)


def read_spec(path):
    spec = json.loads(path.read_text(), parse_float=F)
    pi = tuple(F(p) for p in spec["equilibrium"])
    if not pi or any(p <= 0 for p in pi) or sum(pi) != 1:
        raise ValueError("equilibrium frequencies must be positive and sum to one")
    trees = tuple(Tree(
        t["name"], tuple(map(tuple, t["edges"])), tuple(t["leaves"]),
        tuple((F(a), F(b)) for a, b in t["beta_shapes"]), F(t.get("prior", 1)))
        for t in spec["candidates"])
    sites = tuple(map(tuple, spec["sites"]))
    if not trees or not sites:
        raise ValueError("provide at least one candidate tree and one site")
    if len({tree.name for tree in trees}) != len(trees):
        raise ValueError("candidate names must be distinct")
    if len({tree.leaves for tree in trees}) != 1:
        raise ValueError("the same ordered leaf labels are required for every candidate")
    if any(len(site) != len(trees[0].leaves) or any(
            type(x) is not int or not 0 <= x < len(pi) for x in site) for site in sites):
        raise ValueError("each site must list a valid state index for every ordered leaf")
    return trees, pi, sites


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("specification", type=Path)
    parser.add_argument("--epochs", type=int, default=3)
    parser.add_argument("--size", type=int)
    parser.add_argument("--seed", type=int, default=2026)
    args = parser.parse_args()
    try:
        trees, pi, sites = read_spec(args.specification)
        m = len(sites) if args.size is None else args.size
        if m < 1 or args.epochs < 1:
            raise ValueError("bootstrap size and epoch count must be positive")
    except (ArithmeticError, KeyError, TypeError, ValueError) as error:
        parser.error(str(error))

    rng = Random(args.seed)

    def resample():
        return Counter(rng.choice(sites) for _ in range(m))

    cache = BootstrapCache(trees, pi, resample(), sites)
    for epoch in range(args.epochs):
        changes = cache.replace_multiset(resample()) if epoch else 0
        print(json.dumps({
            "epoch": epoch + 1, "site_changes": changes,
            "posterior": {tree.name: str(p) for tree, p in zip(trees, cache.support())},
        }))


if __name__ == "__main__":
    main()
