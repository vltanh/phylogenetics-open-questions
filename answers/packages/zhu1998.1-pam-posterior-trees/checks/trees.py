"""Fit distance trees and bound quartet support from finite pairwise PAM posteriors."""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
import json

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

PAIR_GROUPS = ((0, 5), (1, 4), (2, 3))
TRIANGLES = ((0, 1, 3), (0, 2, 4), (1, 2, 5), (3, 4, 5))
SPLITS = ("01|23", "02|13", "03|12", "star")


def sparse_matrix(rows, columns, entries):
    row_ids, column_ids, values = zip(*entries) if entries else ([], [], [])
    return coo_matrix((values, (row_ids, column_ids)), shape=(rows, columns)).tocsr()


def pairs(n):
    return list(combinations(range(n), 2))


def read_marginals(config):
    n = len(config["taxa"])
    if n < 4 or len(set(config["taxa"])) != n:
        raise ValueError("give at least four distinct taxon names")
    result = {}
    for i, j in pairs(n):
        support = defaultdict(Fraction)
        for value, mass in config["marginals"][f"{i},{j}"]:
            value = Fraction(str(value))
            mass = Fraction(str(mass))
            if value < 0 or mass < 0:
                raise ValueError("PAM values and probabilities must be nonnegative")
            if mass:
                support[value] += mass
        if sum(support.values()) != 1:
            raise ValueError(f"probabilities for {(i, j)} must sum to 1")
        result[i, j] = dict(sorted(support.items()))
    return result


def edge(u, v):
    return min(u, v), max(u, v)


def caterpillar(n):
    edges = [(0, n), (1, n), (n - 2, 2*n - 3), (n - 1, 2*n - 3)]
    edges.extend((i + 1, n + i) for i in range(1, n - 3))
    edges.extend((i, i + 1) for i in range(n, 2*n - 3))
    return tuple(sorted(edges))


def adjacency(edges):
    adj = defaultdict(list)
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    return adj


def pair_paths(edges, p):
    adj = adjacency(edges)
    paths = {}
    for u, v in p:
        stack = [(u, None, ())]
        while stack:
            node, parent, path = stack.pop()
            if node == v:
                paths[u, v] = path
                break
            stack.extend((child, node, path + (e,)) for child, e in adj[node] if child != parent)
    return paths


def nni_neighbors(edges, n):
    adj = adjacency(edges)
    all_edges = set(edges)
    for u, v in edges:
        if u < n or v < n:
            continue
        a = min(node for node, _ in adj[u] if node != v)
        for b, _ in adj[v]:
            if b != u:
                kept = all_edges - {edge(u, a), edge(v, b)}
                yield tuple(sorted(kept | {edge(u, b), edge(v, a)}))


def risk_lines(marginal):
    mean = sum(x * probability for x, probability in marginal.items())
    probability = partial_mean = 0
    yield -1, mean
    for x, mass in sorted(marginal.items()):
        probability += mass
        partial_mean += x * mass
        yield 2 * probability - 1, mean - 2 * partial_mean


def fit_tree(edges, marginals):
    """Optimize branch lengths on a fixed tree under expected absolute path error."""
    paths = pair_paths(edges, marginals)
    edge_count = len(edges)
    entries = []
    rhs = []
    for m, (pair, marginal) in enumerate(marginals.items()):
        for slope, intercept in risk_lines(marginal):
            row = len(rhs)
            entries.extend((row, e, float(slope)) for e in paths[pair])
            entries.append((row, edge_count + m, -1))
            rhs.append(-float(intercept))
    obj = [0] * edge_count + [1] * len(marginals)
    result = linprog(obj, A_ub=sparse_matrix(len(rhs), len(obj), entries), b_ub=rhs,
                     bounds=(0, None), method="highs")
    if not result.success:
        raise RuntimeError(f"tree fit failed: {result.message}")
    return result.fun, result.x[:edge_count]


def fit_nni(n, marginals):
    """Start at a deterministic caterpillar and stop at an NNI local optimum to numerical tolerance."""
    edges = caterpillar(n)
    cost, lengths = fit_tree(edges, marginals)
    fitted = {edges: (cost, lengths)}
    while True:
        candidates = tuple(nni_neighbors(edges, n))
        for candidate in candidates:
            if candidate not in fitted:
                fitted[candidate] = fit_tree(candidate, marginals)
        best = min(candidates, key=lambda candidate: (fitted[candidate][0], candidate))
        if fitted[best][0] >= cost - 1e-9:
            return {"risk": cost, "edges": [(*e, float(x)) for e, x in zip(edges, lengths)]}
        edges = best
        cost, lengths = fitted[edges]


def triangle(six):
    return all(2 * max(six[i] for i in tri) <= sum(six[i] for i in tri) for tri in TRIANGLES)


def all_combinations_triangle(supports):
    return all(max(supports[i]) <= sum(min(supports[j]) for j in tri if j != i)
               for tri in TRIANGLES for i in tri)


def quartet_type(sums):
    biggest = max(sums)
    count = sums.count(biggest)
    if count == 3:
        return 3
    if count == 2:
        return sums.index(min(sums))
    return None


class QuartetProgram:
    def __init__(self, supports):
        self.rows = {("marginal", i, x): (row, mass)
                     for row, (i, x, mass) in enumerate((i, x, mass)
                     for i, s in enumerate(supports) for x, mass in s.items())}
        self.entries = []
        self.types = []

    def add_row(self, key):
        self.rows[key] = len(self.rows), 0

    def add_variable(self, split, terms):
        column = len(self.types)
        self.types.append(split)
        self.entries.extend((self.rows[key][0], column, value) for key, value in terms)

    def solve(self):
        if not self.types:
            return None
        used_rows = {row for row, _, _ in self.entries}
        if any(mass and row not in used_rows for row, mass in self.rows.values()):
            return None
        rhs = [float(mass) for _, mass in self.rows.values()]
        matrix = sparse_matrix(len(rhs), len(self.types), self.entries)
        result = {}
        for kind, name in enumerate(SPLITS):
            indicator = np.array([s == kind for s in self.types], dtype=float)
            lo = linprog(indicator, A_eq=matrix, b_eq=rhs, method="highs")
            if lo.status == 2:
                return None
            hi = linprog(-indicator, A_eq=matrix, b_eq=rhs, method="highs")
            if not (lo.success and hi.success):
                raise RuntimeError(f"quartet bound failed: {lo.message}; {hi.message}")
            result[name] = [max(0.0, lo.fun), min(1.0, max(0.0, -hi.fun))]
        return result


def full_quartet(supports):
    lp = QuartetProgram(supports)
    for six in product(*supports):
        if triangle(six):
            split = quartet_type(tuple(six[i] + six[j] for i, j in PAIR_GROUPS))
            if split is not None:
                lp.add_variable(split, [(("marginal", i, x), 1) for i, x in enumerate(six)])
    return lp.solve()


def reduced_quartet(supports):
    lp = QuartetProgram(supports)
    sum_supports = [{a + b for a in supports[i] for b in supports[j]} for i, j in PAIR_GROUPS]
    triples = [(3, (s,) * 3) for s in sorted(set.intersection(*sum_supports))]
    for i, sums in enumerate(sum_supports):
        high = set.intersection(*(ss for j, ss in enumerate(sum_supports) if i != j))
        triples.extend((i, tuple(lo if i == j else hi for j in range(3)))
                       for lo, hi in product(sorted(sums), sorted(high)) if lo < hi)

    possible = [set() for _ in PAIR_GROUPS]
    for _, sums in triples:
        for i, s in enumerate(sums):
            possible[i].add(s)

    for block, (i, j) in enumerate(PAIR_GROUPS):
        for s in sorted(possible[block]):
            lp.add_row(("sum", block, s))
        for a, b in product(supports[i], supports[j]):
            if a + b in possible[block]:
                lp.add_variable(None, [(("marginal", i, a), 1), (("marginal", j, b), 1),
                                       (("sum", block, a + b), 1)])
    for kind, sums in triples:
        lp.add_variable(kind, [(("sum", j, s), -1) for j, s in enumerate(sums)])
    return lp.solve()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input")
    parser.add_argument("--full-quartet", action="store_true",
                        help="enumerate the full quartet LP with explicit triangle checks")
    args = parser.parse_args()
    with open(args.input, encoding="utf-8") as source:
        config = json.load(source)
    marginals = read_marginals(config)
    n = len(config["taxa"])
    result = {"tree": fit_nni(n, marginals)}
    if n == 4:
        supports = list(marginals.values())
        exact = args.full_quartet or all_combinations_triangle(supports)
        bounds = full_quartet(supports) if args.full_quartet else reduced_quartet(supports)
        result["quartet"] = {"scope": "coherent_tree_metrics" if exact else "four_point_relaxation",
                             "bounds": bounds}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
