"""Exact JC placement and likelihood guards for small synthetic alignments."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import log1p, prod

ALPHABET = range(4)
UNIFORM = F(1, 4)


def transition(rho, a, b):
    return UNIFORM + rho * ((a == b) - UNIFORM)


def edge(u, v):
    return tuple(sorted((u, v)))


def adjacency(tree):
    neighbors = {}
    for (u, v), rho in tree.items():
        neighbors.setdefault(u, {})[v] = rho
        neighbors.setdefault(v, {})[u] = rho
    return neighbors


def columns(alignment):
    names = tuple(alignment)
    return [dict(zip(names, letters)) for letters in zip(*alignment.values(), strict=True)]


def site_messages(neighbors, site):
    @cache
    def message(u, exclude):
        return tuple(
            (u not in site or site[u] == a)
            * prod(
                sum(transition(rho, a, b) * message(v, u)[b] for b in ALPHABET)
                for v, rho in neighbors[u].items()
                if v != exclude
            )
            for a in ALPHABET
        )

    return message


def split_weights(message, u, v, left, right):
    m_u, m_v = message(u, v), message(v, u)
    return tuple(
        UNIFORM
        * sum(transition(left, a, b) * m_u[b] for b in ALPHABET)
        * sum(transition(right, a, b) * m_v[b] for b in ALPHABET)
        for a in ALPHABET
    )


def likelihood(tree, alignment):
    neighbors = adjacency(tree)
    root = next(iter(neighbors))
    return prod(
        UNIFORM * sum(site_messages(neighbors, site)(root, None))
        for site in columns(alignment)
    )


def split_options(rho):
    """Two interior rational splits, in a reproducible order."""
    left = (1 + F(rho)) / 2
    right = rho / left
    return tuple(dict.fromkeys(((left, right), (right, left))))


def am_gm_bound(coefficients, cap):
    average = sum(coefficients) / len(coefficients)
    return (1 + max(F(0), cap * average)) ** len(coefficients)


def insert(tree, alignment, new_tip, sequence, pendant_grid, *, screen=True):
    """Exactly maximize over split_options and the supplied rational pendant grid."""
    if not pendant_grid or pendant_grid[0] != 0 or tuple(sorted(set(pendant_grid))) != pendant_grid:
        raise ValueError('Supply a strictly increasing pendant grid starting at zero')
    if pendant_grid[-1] >= 1 or new_tip in alignment or len(sequence) != len(next(iter(alignment.values()))):
        raise ValueError('Require a new aligned tip and pendant transmissions below one')
    neighbors = adjacency(tree)
    new_internal = min(min(neighbors), new_tip) - 1
    messages = [site_messages(neighbors, site) for site in columns(alignment)]
    best_choice = None
    best_gain = F(1)
    skipped = 0
    for (u, v), rho in sorted(tree.items()):
        for left, right in split_options(rho):
            if best_choice is None:
                best_choice = (u, v, left, right, F(0))
            coefficients = []
            for message, letter in zip(messages, sequence, strict=True):
                weights = split_weights(message, u, v, left, right)
                coefficients.append(4 * weights[letter] / sum(weights) - 1)
            if screen and am_gm_bound(coefficients, pendant_grid[-1]) <= best_gain:
                skipped += 1
                continue
            for pendant in pendant_grid[1:]:
                gain = prod(1 + pendant * a for a in coefficients)
                if gain > best_gain:
                    best_gain = gain
                    best_choice = (u, v, left, right, pendant)
    u, v, left, right, pendant = best_choice
    result = dict(tree)
    del result[(u, v)]
    result[edge(u, new_internal)] = left
    result[edge(v, new_internal)] = right
    result[edge(new_tip, new_internal)] = pendant
    return result, best_gain, skipped


def complete_weights(tree, site):
    hidden = sorted(set(adjacency(tree)) - site.keys())
    for values in product(ALPHABET, repeat=len(hidden)):
        states = site | dict(zip(hidden, values))
        mass = UNIFORM * prod(transition(rho, states[u], states[v]) for (u, v), rho in tree.items())
        yield states, mass


def expected_matches(tree, alignment):
    """Direct posterior tabulation for regression tests on very small trees."""
    pairs = tuple(combinations(sorted(adjacency(tree)), 2))
    expected = dict.fromkeys(pairs, F(0))
    for site in columns(alignment):
        weighted = list(complete_weights(tree, site))
        normalizer = sum(mass for _, mass in weighted)
        for u, v in pairs:
            expected[(u, v)] += sum(mass for states, mass in weighted if states[u] == states[v]) / normalizer
    return expected


def nni_topologies(tree):
    """Return the incumbent followed by both interchanges on each internal edge."""
    neighbors = adjacency(tree)
    yield tuple(sorted(tree))
    for u, v in sorted(tree):
        if len(neighbors[u]) != 3 or len(neighbors[v]) != 3:
            continue
        swap_u = min(neighbors[u].keys() - {v})
        for swap_v in sorted(neighbors[v].keys() - {u}):
            removed = {edge(u, swap_u), edge(v, swap_v)}
            added = {edge(v, swap_u), edge(u, swap_v)}
            yield tuple(sorted((tree.keys() - removed) | added))


def sem_proposal(tree, alignment, cap=F(63, 64)):
    """Choose a structural EM candidate from the NNI pool using the edge surrogate."""
    counts = expected_matches(tree, alignment)
    sites = len(next(iter(alignment.values())))
    transmissions = {}
    scores = {}
    for pair, matches in counts.items():
        rho = min(cap, max(F(0), (4 * matches - sites) / (3 * sites)))
        transmissions[pair] = rho
        scores[pair] = float(matches) * log1p(3 * float(rho)) + float(sites - matches) * log1p(-float(rho))
    topology = max(nni_topologies(tree), key=lambda edges: sum(scores[pair] for pair in edges))
    return {pair: transmissions[pair] for pair in topology}


def guarded_refine(tree, alignment, proposals=sem_proposal):
    candidate = proposals(tree, alignment)
    return candidate if likelihood(candidate, alignment) > likelihood(tree, alignment) else tree


def step(tree, alignment, new_tip, sequence, pendant_grid, proposals=sem_proposal):
    before = guarded_refine(tree, alignment, proposals)
    attached, gain, skipped = insert(before, alignment, new_tip, sequence, pendant_grid)
    expanded = alignment | {new_tip: sequence}
    after = guarded_refine(attached, expanded, proposals)
    return before, attached, after, gain, skipped


def build_tree(alignment, taxon_order, pendant_grid, seed_transmission=F(1, 2)):
    """Construct a tree from a three-tip seed using one guarded move on each side."""
    if len(taxon_order) < 3 or len(set(taxon_order)) != len(taxon_order) or set(taxon_order) != set(alignment):
        raise ValueError('Supply an order containing each taxon exactly once and at least three taxa')
    lengths = {len(sequence) for sequence in alignment.values()}
    if len(lengths) != 1 or not next(iter(lengths)):
        raise ValueError('Supply aligned sequences with a positive common length')
    if any(letter not in ALPHABET for sequence in alignment.values() for letter in sequence):
        raise ValueError('Supply fully observed letters from 0 through 3')
    if not 0 <= seed_transmission < 1:
        raise ValueError('The seed transmission must be in [0, 1)')
    root = min(taxon_order) - 1
    seed = taxon_order[:3]
    tree = {edge(root, tip): F(seed_transmission) for tip in seed}
    prefix = {tip: alignment[tip] for tip in seed}
    for tip in taxon_order[3:]:
        _, _, tree, _, _ = step(tree, prefix, tip, alignment[tip], pendant_grid)
        prefix[tip] = alignment[tip]
    return tree
