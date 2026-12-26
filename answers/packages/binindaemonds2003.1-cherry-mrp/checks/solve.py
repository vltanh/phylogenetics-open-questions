#!/usr/bin/env python3
"""Exact weighted MRP for fully sampled source trees with cherry clades only.

Example input
{"taxa": ["a", ...], "sources": [
  {"weight": "3/2", "cherries": [["a", "b"], ...]}, ...],
  "queries": [["a", "b", "c"], ...]}
Each source has the same entire taxon set. Its listed cherries must be disjoint.
All weights are exact nonnegative rationals. The solver uses NetworkX.
"""
import argparse
from fractions import Fraction
from functools import reduce
from math import lcm
import json
import sys

try:
    import networkx as nx
except ImportError as exc:
    raise SystemExit("Install requirements: python -m pip install -r checks/requirements.txt") from exc


def parse_profile(data):
    if not isinstance(data["taxa"], (list, tuple)) or not all(isinstance(x, str) for x in data["taxa"]):
        raise ValueError("Taxa must be a list of strings")
    taxa = tuple(data["taxa"])
    if len(taxa) < 3 or len(set(taxa)) != len(taxa):
        raise ValueError("At least three distinct taxa are required")
    index = {x: i for i, x in enumerate(taxa)}
    weights = {}
    for source in data.get("sources", []):
        value = source.get("weight", 1)
        if type(value) not in (int, str):
            raise ValueError("Use integer or rational-string weights, never floating point")
        a = Fraction(value)
        if a < 0:
            raise ValueError("Weights must be nonnegative")
        used = set()
        for cherry in source.get("cherries", []):
            if (not isinstance(cherry, (list, tuple)) or len(cherry) != 2
                    or any(not isinstance(x, str) or x not in index for x in cherry)):
                raise ValueError("Each cherry contains two named input taxa")
            pair = tuple(sorted(index[x] for x in cherry))
            if pair[0] == pair[1] or used.intersection(pair):
                raise ValueError("A source's cherries must be distinct and disjoint")
            used.update(pair)
            weights[pair] = weights.get(pair, Fraction(0)) + a
    queries = []
    for query in data.get("queries", []):
        if (not isinstance(query, (list, tuple)) or any(not isinstance(x, str) or x not in index for x in query)
                or len(query) != len(set(query))):
            raise ValueError("A queried clade must have distinct named input taxa")
        C = frozenset(index[x] for x in query)
        if not 2 <= len(C) < len(taxa):
            raise ValueError("Queries must be proper nontrivial clades")
        queries.append(C)
    return taxa, weights, queries


class MatchingOracle:
    """Rational input is scaled once. Blossom uses exact integer arithmetic."""
    def __init__(self, n, weights):
        self.n = n
        self.weights = dict(weights)
        self.scale = reduce(lcm, (v.denominator for v in weights.values()), 1)
        self.integer_weights = {e: int(v * self.scale) for e, v in weights.items() if v > 0}
        self.cache = {}
        self.calls = 0

    def solve(self, vertices=None, forbidden=frozenset()):
        if vertices is None:
            vertices = frozenset(range(self.n))
        vertices, forbidden = frozenset(vertices), frozenset(forbidden)
        key = vertices, forbidden
        if key in self.cache:
            return self.cache[key]
        graph = nx.Graph()
        graph.add_nodes_from(sorted(vertices))
        graph.add_weighted_edges_from((a, b, w) for (a, b), w in self.integer_weights.items()
                                     if a in vertices and b in vertices and (a, b) not in forbidden)
        selected = frozenset(tuple(sorted(e)) for e in
                             nx.max_weight_matching(graph, maxcardinality=False, weight="weight"))
        value = Fraction(sum(self.integer_weights[e] for e in selected), self.scale)
        self.calls += 1
        self.cache[key] = value, selected
        return value, selected


def star_tree(vertices, matching):
    """An actual rooted multifurcating tree, in nested tuple/leaf representation."""
    vertices = frozenset(vertices)
    matching = tuple(sorted(matching))
    covered = set().union(*(set(e) for e in matching)) if matching else set()
    children = list(matching) + sorted(vertices - covered)
    children.sort(key=repr)
    return children[0] if len(children) == 1 else tuple(children)


def force_clade_tree(n, C, inside, outside):
    C = frozenset(C)
    left = star_tree(C, inside)
    rest = frozenset(range(n)) - C
    matching = tuple(sorted(outside))
    covered = set().union(*(set(e) for e in matching)) if matching else set()
    children = [left] + list(matching) + sorted(rest - covered)
    children.sort(key=repr)
    return tuple(children)


def refine(tree):
    """Resolve sibling groups while preserving each existing cluster."""
    if isinstance(tree, int):
        return tree
    layer = [refine(child) for child in tree]
    while len(layer) > 1:
        layer = [(layer[i], layer[i+1]) for i in range(0, len(layer)-1, 2)] + (
            [layer[-1]] if len(layer) % 2 else [])
    return layer[0]


def avoiding_tree(n, matching, clade):
    """Refine a matching star missing the requested proper clade."""
    atoms = list(star_tree(range(n), matching))
    inside, outside = [], []
    for atom in atoms:
        leaves = frozenset([atom]) if isinstance(atom, int) else frozenset(atom)
        if leaves == clade:
            raise ValueError("The matching already requires this clade")
        if leaves <= clade:
            inside.append(atom)
        elif leaves.isdisjoint(clade):
            outside.append(atom)
        else:
            # A crossing cherry rules out the requested clade.
            return refine(atoms)
    # A union of several inside atoms conflicts with this crossing cluster.
    cross = (inside.pop(), outside.pop())
    return refine([cross] + inside + outside)


def newick(tree, taxa):
    if isinstance(tree, int):
        return "'" + taxa[tree].replace("'", "''") + "'"
    return "(" + ",".join(newick(c, taxa) for c in tree) + ")"


def solve_data(data):
    taxa, weights, queries = parse_profile(data)
    n = len(taxa)
    universe = frozenset(range(n))
    oracle = MatchingOracle(n, weights)
    nu, matching = oracle.solve()
    total = sum(weights.values(), Fraction(0))
    optimum = 2 * total - nu
    forced = []
    for edge in sorted(matching):
        without, _ = oracle.solve(forbidden=frozenset([edge]))
        if without < nu:
            forced.append(edge)
    result = {
        "status": "Partial result for binindaemonds2003.1",
        "minimum_mrp_score": str(optimum),
        "maximum_matching_weight": str(nu),
        "matching": [[taxa[a], taxa[b]] for a, b in sorted(matching)],
        "optimal_tree": newick(star_tree(universe, matching), taxa) + ";",
        "binary_optimal_tree": newick(refine(star_tree(universe, matching)), taxa) + ";",
        "strict_consensus": newick(star_tree(universe, forced), taxa) + ";",
        "forced_cherries": [[taxa[a], taxa[b]] for a, b in forced],
        "queries": [],
    }
    for C in queries:
        inside_value, inside = oracle.solve(C)
        outside_value, outside = oracle.solve(universe - C)
        constrained = 2 * total - inside_value - outside_value
        witness = force_clade_tree(n, C, inside, outside)
        query = {
            "clade": [taxa[x] for x in sorted(C)],
            "minimum_score_with_clade": str(constrained),
            "forcing_penalty": str(constrained - optimum),
            "possible_in_an_optimum": constrained == optimum,
            "forced_in_every_optimum": len(C) == 2 and tuple(sorted(C)) in forced,
            "best_tree_with_clade": newick(witness, taxa) + ";",
            "binary_tree_with_clade": newick(refine(witness), taxa) + ";",
        }
        if len(C) == 2 and tuple(sorted(C)) in matching:
            edge = tuple(sorted(C))
            without, avoiding = oracle.solve(forbidden=frozenset([edge]))
        else:
            without, avoiding = nu, matching
        query["minimum_score_without_clade"] = str(2 * total - without)
        query["exclusion_penalty"] = str(nu - without)
        query["binary_tree_without_clade"] = newick(avoiding_tree(n, avoiding, C), taxa) + ";"
        result["queries"].append(query)
    result["matching_calls"] = oracle.calls
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", help="JSON source profile")
    args = p.parse_args()
    with open(args.input) as handle:
        data = json.load(handle)
    print(json.dumps(solve_data(data), indent=2))


if __name__ == "__main__":
    main()
