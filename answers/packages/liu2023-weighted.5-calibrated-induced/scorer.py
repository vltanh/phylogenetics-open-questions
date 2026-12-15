"""Exact reference scorer for calibrated weighted induced length.

A full candidate is a finite undirected tree supplied as adjacency lists,
with taxon labels on its leaves. A locus gives the observed taxon set,
coverage probabilities, and one observed side and pair of support
factors per internal gene edge. The scorer accepts fitted factors from an
external procedure and does not estimate them.
"""

from collections import Counter, deque
from itertools import combinations
from math import comb
from dataclasses import dataclass
from fractions import Fraction as Q


@dataclass(frozen=True)
class MarkedSplit:
    side: frozenset
    support: Q
    conditional_mean: Q


@dataclass(frozen=True)
class Locus:
    taxa: frozenset
    reference_mass: Q
    propensity: Q
    splits: tuple[MarkedSplit, ...]


def restrict_tree(tree, taxa):
    adjacency = {v: set(neighbors) for v, neighbors in tree.items()}
    wanted = frozenset(taxa)
    if len(wanted) < 4 or not wanted <= adjacency.keys():
        raise ValueError("Each scored locus must cover at least four known taxa")
    if any(len(adjacency[v]) != 1 for v in wanted):
        raise ValueError("A sampled label must be a leaf of the candidate")
    pending = deque(v for v in adjacency if len(adjacency[v]) <= 1 and v not in wanted)
    while pending:
        v = pending.popleft()
        if v in adjacency and len(adjacency[v]) <= 1:
            for u in adjacency.pop(v):
                adjacency[u].remove(v)
                if u not in wanted and len(adjacency[u]) <= 1:
                    pending.append(u)
    for v in list(adjacency):
        if v not in wanted and len(adjacency[v]) == 2:
            a, b = adjacency.pop(v)
            adjacency[a].remove(v)
            adjacency[b].remove(v)
            adjacency[a].add(b)
            adjacency[b].add(a)
    if any(len(adjacency[v]) != (1 if v in wanted else 3) for v in adjacency):
        raise ValueError("The restricted candidate must be binary")
    return adjacency


def pair_coefficients(tree, taxa):
    induced = restrict_tree(tree, taxa)
    result = {}
    for a in taxa:
        visited = {a}
        pending = deque([(a, 0)])
        while pending:
            node, edges = pending.popleft()
            if node != a and node in taxa:
                result[a, node] = Q(1, 2 ** (edges - 1))
            for neighbor in induced[node] - visited:
                visited.add(neighbor)
                pending.append((neighbor, edges + 1))
    return result


def split_score(coefficients, taxa, side):
    if not side or not side < taxa:
        raise ValueError("A split must have two nonempty sides")
    return sum((coefficients[a, b] for a in side for b in taxa - side), Q(0))


def induced_score(candidate, loci):
    coefficients_by_mask = {}
    score = Q(0)
    for locus in loci:
        if locus.reference_mass == 0:
            continue
        if not (0 < locus.reference_mass <= 1 and 0 < locus.propensity <= 1):
            raise ValueError("Scored coverage factors must lie in (0, 1]")
        if locus.taxa not in coefficients_by_mask:
            coefficients_by_mask[locus.taxa] = pair_coefficients(candidate, locus.taxa)
        coefficients = coefficients_by_mask[locus.taxa]
        for edge in locus.splits:
            if not (0 <= edge.support <= 1 and 0 < edge.conditional_mean <= 1):
                raise ValueError("Invalid branch support or conditional mean")
            mass = split_score(coefficients, locus.taxa, edge.side)
            score += locus.reference_mass * edge.support * mass / (
                locus.propensity * edge.conditional_mean
            )
    return score


def minimize(candidates, loci):
    """Return every minimum-scoring candidate ID and its exact score."""
    locus_records = tuple(loci)
    scores = {label: induced_score(tree, locus_records) for label, tree in candidates.items()}
    best = min(scores.values())
    return {label for label, score in scores.items() if score == best}, best


def binary_trees(labels):
    """Enumerate labeled unrooted binary trees by insertion on each edge."""
    center = ("internal", 0)
    states = [{center: set(labels[:3]), **{leaf: {center} for leaf in labels[:3]}}]
    for i, leaf in enumerate(labels[3:], start=1):
        branch = ("internal", i)
        new = []
        for tree in states:
            edges = {frozenset((a, b)) for a, nbrs in tree.items() for b in nbrs}
            for a, b in edges:
                copy = {node: set(nbrs) for node, nbrs in tree.items()}
                copy[a].remove(b)
                copy[b].remove(a)
                copy[a].add(branch)
                copy[b].add(branch)
                copy[branch] = {a, b, leaf}
                copy[leaf] = {branch}
                new.append(copy)
        states = new
    return states


def pattern_counts(rows):
    """Return the site counts supporting 01|23, 02|13 and 03|12."""
    if len(rows) != 4 or len(rows[0]) == 0 or len({len(row) for row in rows}) != 1:
        raise ValueError("Supply aligned, nonempty sequences on a quartet")
    counts = [0, 0, 0]
    for a, b, c, d in zip(*rows):
        if a == b and c == d and a != c:
            counts[0] += 1
        elif a == c and b == d and a != b:
            counts[1] += 1
        elif a == d and b == c and a != b:
            counts[2] += 1
    return counts


def plurality(counts, sites, mix=Q(1), rng=None):
    """Average over uniform ties or sample a single winner with the given RNG."""
    if not 0 <= mix <= 1 or sites <= 0 or len(counts) != 3 or min(counts) < 0 or sum(counts) > sites:
        raise ValueError("Invalid quartet counts or support mix")
    top = max(counts)
    winners = [i for i, count in enumerate(counts) if count == top]
    if rng is not None:
        winners = [int(rng.choice(winners))]
    share = (1 - mix + mix * Q(int(top), sites)) / len(winners)
    return [(i, share) for i in winners]


def quartet_masses(alignments, mix=Q(1), rng=None):
    """Average the marked quartet scores within each independently sampled locus."""
    mass = Counter()
    for alignment in alignments:
        if not alignment:
            continue
        if any(not seq or set(seq) - set("ACGT") for seq in alignment.values()):
            raise ValueError("Use uppercase, ungapped DNA and omit missing taxa")
        sizes = {len(seq) for seq in alignment.values()}
        if len(sizes) != 1:
            raise ValueError("Unaligned sequences in a locus")
        sites = sizes.pop()
        for q in combinations(sorted(alignment), 4):
            counts = pattern_counts([alignment[x] for x in q])
            for i, w in plurality(counts, sites, mix, rng):
                mass[q, i] += w / comb(len(alignment), 4)
    return mass


def estimate(alignments, mix=Q(1), rng=None):
    """Return the optimal trees and total weighted induced length."""
    alignments = list(alignments)
    labels = sorted({x for locus in alignments for x in locus})
    if len(labels) < 4:
        raise ValueError("At least four distinct taxa are required")
    loci = [Locus(frozenset(q), Q(1), Q(1), (MarkedSplit(frozenset((q[0], q[i+1])), w, Q(1)),))
            for (q, i), w in quartet_masses(alignments, mix, rng).items() if w]
    candidates = {}
    for tree in binary_trees(labels):
        def render(node, parent):
            if node in labels:
                return node
            return "(" + ",".join(sorted(render(v, node) for v in tree[node] if v != parent)) + ")"
        adjacent = next(iter(tree[labels[0]]))
        candidates[render(adjacent, None) + ";"] = tree
    return minimize(candidates, loci)


if __name__ == "__main__":
    import argparse
    import json
    import random
    import re
    from pathlib import Path

    parser = argparse.ArgumentParser(description="Exact induced scoring on small DNA alignments")
    parser.add_argument("input", type=Path, help="JSON list of taxon to DNA maps")
    parser.add_argument("--mix", type=Q, default=Q(1))
    parser.add_argument("--seed", type=int, help="Sample uniform ties instead of averaging")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    if not 0 <= args.mix <= 1:
        parser.error("The mixing weight must be between zero and one")
    if any(not re.fullmatch("[a-zA-Z0-9_.]+", name) for row in data for name in row):
        parser.error("Taxon labels must be simple Newick identifiers")
    rng = None if args.seed is None else random.Random(args.seed)
    trees, score = estimate(data, args.mix, rng)
    print(json.dumps({"score": str(score), "trees": sorted(trees)}))
