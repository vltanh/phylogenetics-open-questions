#!/usr/bin/env python3
"""Read a tree-child network and gene tree; return an exact D/L profile.

Usage: python checks/run.py checks/example.json [--output result.json]
Weights are nonnegative rational numbers, written as JSON integers or strings.
Every output vector includes one ordinary displayed species tree.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path

from solver import Network, exact_profile


def gene_tree(value, species):
    if isinstance(value, str):
        if value not in species:
            raise ValueError(f"Gene label {value!r} does not occur in the network")
        return value
    if not isinstance(value, list) or len(value) != 2:
        raise ValueError("Each gene node must be a species-label string or a two-element list")
    return gene_tree(value[0], species), gene_tree(value[1], species)


def rational(value):
    if isinstance(value, bool):
        raise ValueError("A cost weight must be a nonnegative rational number")
    result = Fraction(str(value))
    if result < 0:
        raise ValueError("Cost weights must be nonnegative")
    return result


def show(value):
    return value.numerator if value.denominator == 1 else str(value)


def solve(data):
    spec = data["network"]
    children = {int(k): tuple(int(v) for v in vs) for k, vs in spec["children"].items()}
    labels = {int(k): str(v) for k, v in spec["labels"].items()}
    if not children:
        raise ValueError("The network must have at least one vertex")
    if any(v < 0 for v in children):
        raise ValueError("Vertex identifiers must be nonnegative integers")
    if any(len(set(vs)) != len(vs) for vs in children.values()):
        raise ValueError("Parallel arcs are not supported")
    if any(c not in children for vs in children.values() for c in vs):
        raise ValueError("Every child must have its own entry in network.children")
    if set(labels) != {v for v, vs in children.items() if not vs}:
        raise ValueError("Exactly the leaf vertices must have species labels")
    network = Network(children, labels).validate()
    gene = gene_tree(data["gene_tree"], set(labels.values()))
    counters = Counter()
    frontier = exact_profile(gene, network, counters)
    vectors = [
        {"duplications": d, "losses": loss, "displayed_tree": frontier[d, loss]}
        for d, loss in sorted(frontier)
    ]
    queries = []
    for weight in data.get("weights", [{"duplication": 1, "loss": 1}]):
        a, b = rational(weight["duplication"]), rational(weight["loss"])
        best = min(a * d + b * loss for d, loss in frontier)
        queries.append({
            "duplication_weight": show(a),
            "loss_weight": show(b),
            "minimum_cost": show(best),
            "optimal_profile_vectors": [
                [d, loss] for d, loss in sorted(frontier) if a * d + b * loss == best
            ],
        })
    return {
        "model": "Rooted binary gene tree; binary tree-child species network; local LCA loss below the gene-root image",
        "witness_scope": "One displayed tree per Pareto vector; zero-weight queries can have additional dominated ties",
        "pareto_frontier": vectors,
        "weight_queries": queries,
        "counters": dict(sorted(counters.items())),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        result = solve(json.loads(args.input.read_text()))
    except (ValueError, KeyError, TypeError, AssertionError, StopIteration) as error:
        parser.error(f"Invalid input or unsupported network: {error}")
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
