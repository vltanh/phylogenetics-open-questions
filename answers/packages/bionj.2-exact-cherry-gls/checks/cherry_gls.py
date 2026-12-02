"""Quadratic-time GLS and variance diagonals for multiplicative path overlap."""

import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
import json
import math
from pathlib import Path


def edge_key(u, v):
    if u < v:
        return u, v
    return v, u


def adjacency(edges):
    tree = {}
    for (u, v), factor in edges.items():
        if u == v:
            raise ValueError("loops do not belong to a tree")
        tree.setdefault(u, {})[v] = factor
        tree.setdefault(v, {})[u] = factor
    if not tree:
        raise ValueError("the tree must have three or more leaves")
    for neighbors in tree.values():
        if len(neighbors) not in (1, 3):
            raise ValueError("expected an unrooted binary tree")
    seen = set()
    pending = [next(iter(tree))]
    while pending:
        u = pending.pop()
        if u not in seen:
            seen.add(u)
            pending.extend(v for v in tree[u] if v not in seen)
    if len(seen) != len(tree) or len(edges) != len(tree) - 1:
        raise ValueError("the supplied edges must form one tree")
    return tree


def leaves(tree):
    return {u for u, neighbors in tree.items() if len(neighbors) == 1}


def pair_keys(labels):
    return set(combinations(sorted(labels), 2))


def rooted_mean(tree, root, data):
    """BLUE of a common mean with unit covariance at root and product at each MRCA."""
    order = [root]
    parent = {root: None}
    rho = {root: 1}
    increment = {}
    for u in order:
        for v, factor in tree[u].items():
            if v != parent[u]:
                parent[v] = u
                rho[v] = rho[u] * factor
                increment[v] = rho[u] * (factor - 1)
                order.append(v)

    known = {}
    for u in reversed(order):
        if u in data:
            known[u] = data[u], 0
            continue
        children = []
        for v in tree[u]:
            if parent.get(v) == u:
                value, variance = known[v]
                children.append((value, variance + increment[v]))
        value, variance = children[0]
        for other_value, other_variance in children[1:]:
            total = variance + other_variance
            value = (other_variance * value + variance * other_value) / total
            variance = variance * other_variance / total
        known[u] = value, variance
    mean, below_root = known[root]
    return mean, 1 + below_root


@dataclass(frozen=True)
class Reduction:
    first: tuple
    second: tuple
    stem: tuple
    mix: object
    pair_sum: object
    contrast: object
    sum_var: object
    contrast_var: object
    sum_contrast_cov: object
    sum_stem_cov: object


def select_cherry(tree, active, reverse_order):
    candidates = ((u, *(v for v in tree[u] if v in active))
                  for u in tree if u not in active)
    choose = max if reverse_order else min
    u, a, b = choose(candidate for candidate in candidates if len(candidate) == 3)
    return u, min(a, b), max(a, b)


def fit(multipliers, distances, *, reverse_order=False):
    """Return edge GLS estimates and marginal variance factors, without a dense matrix."""
    if any(not factor > 1 or factor == math.inf for factor in multipliers.values()):
        raise ValueError("every edge multiplier must be finite and strictly above one")
    tree = adjacency(multipliers)
    active = leaves(tree)
    if len(active) < 3 or set(distances) != pair_keys(active):
        raise ValueError("expected one complete set of unordered leaf-pair distances")
    y = dict(distances)
    steps = []
    while len(active) > 3:
        root, i, j = select_cherry(tree, active, reverse_order)
        stem = next(v for v in tree[root] if v not in (i, j))
        vi = tree[root].pop(i) - 1
        vj = tree[root].pop(j) - 1
        del tree[i], tree[j]
        active.remove(i)
        active.remove(j)
        shift = vi * vj / (vi + vj)
        mix = vj / (vi + vj)
        contrast = {}
        for k in active:
            left = y.pop(edge_key(i, k))
            right = y.pop(edge_key(j, k))
            y[edge_key(root, k)] = mix * left + (1 - mix) * right
            contrast[k] = left - right
        difference, difference_var = rooted_mean(tree, root, contrast)
        steps.append(Reduction(
            edge_key(root, i), edge_key(root, j), edge_key(root, stem),
            mix, y.pop(edge_key(i, j)), difference,
            vi + vj + vi * vj, (vi + vj) * difference_var, vi - vj, 2 * shift,
        ))
        factor = tree[root][stem] * (1 + shift)
        tree[root][stem] = tree[stem][root] = factor
        active.add(root)

    root = next(u for u in tree if u not in active)
    fitted, variances = {}, {}
    for i in active:
        j, k = sorted(active - {i})
        a, b, c = (tree[root][v] - 1 for v in (i, j, k))
        limb = edge_key(root, i)
        fitted[limb] = (y[edge_key(i, j)] + y[edge_key(i, k)] - y[edge_key(j, k)]) / 2
        variances[limb] = a + (a * b + a * c + b * c) / 4

    for step in reversed(steps):
        s, d = step.pair_sum, step.contrast
        fitted[step.first] = (s + d) / 2
        fitted[step.second] = (s - d) / 2
        bias_weight = 2 * step.mix - 1
        fitted[step.stem] -= (s + bias_weight * d) / 2
        vs, vd, cov = step.sum_var, step.contrast_var, step.sum_contrast_cov
        variances[step.first] = (vs + vd + 2 * cov) / 4
        variances[step.second] = (vs + vd - 2 * cov) / 4
        variances[step.stem] += (vs + bias_weight ** 2 * vd + 2 * bias_weight * cov) / 4
        variances[step.stem] -= step.sum_stem_cov
    return fitted, variances


def representative(tree, start, forbidden):
    here, last = start, forbidden
    while len(tree[here]) > 1:
        here, last = next(v for v in tree[here] if v != last), here
    return here


def pilot_multipliers(edges, distances, floor, cfn_scale=0.5):
    tree = adjacency(edges)
    answer = {}
    for u, v in edges:
        if len(tree[v]) == 1:
            u, v = v, u
        outside = [representative(tree, child, v) for child in tree[v] if child != u]
        c, d = outside
        if len(tree[u]) == 1:
            length = (distances[edge_key(u, c)] + distances[edge_key(u, d)] -
                      distances[edge_key(c, d)]) / 2
        else:
            a, b = [representative(tree, child, u) for child in tree[u] if child != v]
            length = (distances[edge_key(a, c)] + distances[edge_key(b, d)] -
                      distances[edge_key(a, b)] - distances[edge_key(c, d)]) / 2
        answer[edge_key(u, v)] = math.exp(2 * max(floor, length) / cfn_scale)
    return answer


def corrected_binary_distances(observations):
    lengths = {len(word) for word in observations.values()}
    if len(lengths) != 1 or not next(iter(lengths)) or any(
        set(word) - {"0", "1"} for word in observations.values()
    ):
        raise ValueError("expected a nonempty binary alignment of equal length")
    count = next(iter(lengths))
    floor = count ** -0.25
    y = {}
    for u, v in combinations(sorted(observations), 2):
        differences = sum(x != z for x, z in zip(observations[u], observations[v]))
        correlation = 1 - 2 * differences / count
        y[u, v] = -math.log(max(floor, correlation)) / 2
    return y, count, floor


def read_pairs(entries, parse):
    pairs = {}
    for u, v, value in entries:
        key = edge_key(u, v)
        if key in pairs:
            raise ValueError(f"duplicate edge or pair: {key}")
        pairs[key] = parse(value)
    return pairs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    args = parser.parse_args()
    try:
        data = json.loads(args.problem.read_text())
        if "binary_alignment" in data:
            observations = dict(data["binary_alignment"])
            if len(observations) != len(data["binary_alignment"]):
                raise ValueError("duplicate alignment label")
            edges = read_pairs([(*edge, 1) for edge in data["edges"]], int)
            distances, count, floor = corrected_binary_distances(observations)
            multipliers = pilot_multipliers(edges, distances, floor)
            scale = 1 / (4 * count)
        else:
            multipliers = read_pairs(data["multipliers"], lambda q: Fraction(str(q)))
            distances = read_pairs(data["distances"], lambda q: Fraction(str(q)))
            scale = 1
        fitted, variances = fit(multipliers, distances)
        result = [
            {"edge": edge, "length": str(fitted[edge]), "variance": str(scale * variances[edge])}
            for edge in sorted(fitted)
        ]
        print(json.dumps(result, indent=2))
    except (KeyError, OSError, ValueError, OverflowError, ZeroDivisionError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
