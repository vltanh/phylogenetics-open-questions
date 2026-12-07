"""Exact Zhu block-prior alignment with coordinate-specific matrix regimes."""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import prod


START = (0, 0, 0, "D")
UNSET = -1


@dataclass(frozen=True)
class Model:
    """Observed odds and destination-specific regime kernels for one global setting."""

    background_weight: Fraction
    odds: dict
    transitions: dict


def log_odds_inputs(x, y, first_background, second_background, emissions):
    """Convert joint matrices to per-coordinate odds without taking logarithms."""
    x, y = tuple(x), tuple(y)
    first = [Fraction(first_background[a]) for a in x]
    second = [Fraction(second_background[b]) for b in y]
    if any(value <= 0 for value in first + second):
        raise ValueError("observed residue backgrounds must be positive")
    background = prod(first) * prod(second)
    odds = {}
    for i, a in enumerate(x, start=1):
        for j, b in enumerate(y, start=1):
            denominator = first[i - 1] * second[j - 1]
            odds[i, j] = tuple(Fraction(e[a, b]) / denominator for e in emissions)
    return background, odds


def independent_collapse(model, priors):
    """Average odds in probability space for independent coordinate-pair labels."""
    odds = {
        cell: (sum(q * v for q, v in zip(priors[cell], options, strict=True)),)
        for cell, options in model.odds.items()
    }
    transitions = {cell: {UNSET: (1,), 0: (1,)} for cell in odds}
    return Model(model.background_weight, odds, transitions)


def grid_nodes(n, m, cap):
    return product(range(n + 1), range(m + 1), range(cap + 1), ("C", "D", "R"))


def successors(node, n, m, cap):
    i, j, blocks, last = node
    if i < n and last != "R":
        yield (i + 1, j, blocks, "D")
    if j < m:
        yield (i, j + 1, blocks, "R")
    new_blocks = blocks + (last != "C")
    if i < n and j < m and new_blocks <= cap:
        yield (i + 1, j + 1, new_blocks, "C")


def block_counts(n, m, cap):
    counts = defaultdict(int, {START: 1})
    for node in grid_nodes(n, m, cap):
        if counts.get(node):
            for target in successors(node, n, m, cap):
                counts[target] += counts[node]
    return [sum(counts[n, m, k, state] for state in ("C", "D", "R")) for k in range(cap + 1)]


def outgoing(node, label, shape, model):
    for target in successors(node, *shape):
        if target[3] != "C":
            yield target, label, 1
            continue
        cell = target[:2]
        for new_label, (prob, score) in enumerate(zip(
            model.transitions[cell][label], model.odds[cell], strict=True
        )):
            if prob and score:
                yield target, new_label, prob * score


def forward_backward(shape, terminal_weights, model):
    n, m, cap = shape
    forward = {START: {UNSET: Fraction(1)}}
    active_nodes = []
    for node in grid_nodes(n, m, cap):
        incoming = forward.get(node)
        if incoming is None:
            continue
        active_nodes.append(node)
        for label, weight in incoming.items():
            for target, new_label, multiplier in outgoing(node, label, shape, model):
                next_states = forward.setdefault(target, defaultdict(Fraction))
                next_states[new_label] += weight * multiplier

    backward = {}
    block_weights = [Fraction(0)] * (cap + 1)
    matches = defaultdict(Fraction)
    for node in reversed(active_nodes):
        i, j, blocks, move = node
        at_end = i == n and j == m
        tails = {}
        for label, prefix in forward[node].items():
            if at_end:
                suffix = terminal_weights[blocks]
                block_weights[blocks] += prefix * suffix
            else:
                suffix = sum(
                    multiplier * backward[target][new_label]
                    for target, new_label, multiplier in outgoing(node, label, shape, model)
                )
            tails[label] = suffix
            if move == "C":
                matches[i, j, label] += prefix * suffix
        backward[node] = tails
    return block_weights, matches


def posterior(n, m, block_prior, models):
    """Return evidence and joint marginals of global setting, block count and local labels."""
    cap = len(block_prior) - 1
    if cap < 0 or min(block_prior) < 0 or sum(block_prior) != 1:
        raise ValueError("block prior must be a probability vector")
    counts = block_counts(n, m, cap)
    if any(prior and count == 0 for prior, count in zip(block_prior, counts)):
        raise ValueError("positive prior on an infeasible block count")
    weights = [Fraction(prior, count) if count else 0 for prior, count in zip(block_prior, counts)]
    blocks_by_model, matches_by_model = [], []
    for model in models:
        block_sums, match_sums = forward_backward((n, m, cap), weights, model)
        blocks_by_model.append(tuple(model.background_weight * value for value in block_sums))
        matches_by_model.append({event: model.background_weight * value for event, value in match_sums.items() if value})
    evidence = sum(sum(sums) for sums in blocks_by_model)
    if evidence <= 0:
        raise ValueError("observations have zero prior predictive probability")
    return (
        evidence,
        [tuple(value / evidence for value in values) for values in blocks_by_model],
        [{event: value / evidence for event, value in matches.items()} for matches in matches_by_model],
    )


def recover_local_labels(collapsed_matches, original_odds, priors):
    """Disaggregate joint match probabilities after independent-label collapse."""
    result = {}
    for (i, j, _), mass in collapsed_matches.items():
        entries = [p * u for p, u in zip(priors[i, j], original_odds[i, j], strict=True)]
        total = sum(entries)
        for label, contribution in enumerate(entries):
            if contribution:
                result[i, j, label] = mass * contribution / total
    return result
