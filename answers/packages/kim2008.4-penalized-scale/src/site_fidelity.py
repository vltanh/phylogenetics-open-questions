"""Site-specific Jukes–Cantor likelihood and variance-penalized ascent."""

from dataclasses import dataclass
import numpy as np


@dataclass(frozen=True)
class Tree:
    neighbors: tuple[tuple[int, ...], ...]
    tips: int
    edges: tuple[tuple[int, int], ...]
    index: dict[tuple[int, int], int]
    order: tuple[int, ...]
    parent: tuple[int, ...]

    @classmethod
    def build(cls, neighbors, tips):
        adjacency = tuple(tuple(row) for row in neighbors)
        edges = tuple((u, v) for u, row in enumerate(adjacency) for v in row if u < v)
        index = {(a, b): i for i, (u, v) in enumerate(edges) for a, b in ((u, v), (v, u))}
        root = tips
        order = [root]
        parent = [-1] * len(adjacency)
        for u in order:
            for v in adjacency[u]:
                if v != parent[u]:
                    parent[v] = u
                    order.append(v)
        return cls(adjacency, tips, edges, index, tuple(order), tuple(parent))


def fold_tree(tips):
    """A fixed labelled tree for tests and synthetic timing."""
    rows = [set() for _ in range(tips)]

    def join(u, v):
        rows[u].add(v)
        rows[v].add(u)

    def clade(leaves):
        if len(leaves) == 1:
            return leaves[0]
        mid = len(leaves) // 2
        achild, bchild = clade(leaves[:mid]), clade(leaves[mid:])
        parent = len(rows)
        rows.append(set())
        join(parent, achild)
        join(parent, bchild)
        return parent

    root = len(rows)
    rows.append(set())
    bounds = (0, tips // 3, 2 * tips // 3, tips)
    for a, b in zip(bounds, bounds[1:]):
        join(root, clade(tuple(range(a, b))))
    return Tree.build([sorted(row) for row in rows], tips)


def compress_patterns(patterns, q):
    """Count equality patterns up to an alphabet permutation for each site."""
    sites = np.asarray(patterns)
    count, tips = sites.shape
    order = np.arange(tips)[None, :]
    first = np.stack([np.min(np.where(sites == i, order, tips), axis=1) for i in range(q)], axis=1)
    rank = np.argsort(np.argsort(first, axis=1, kind="stable"), axis=1, kind="stable")
    canonical = rank[np.arange(count)[:, None], sites]
    return np.unique(canonical, axis=0, return_counts=True)


def penalty_scale(lam, q, weights):
    return lam * (q - 1) / (q*q * weights.sum())


def mean_by_edge(fidelities, weights):
    return np.sum(fidelities * weights[None, :], axis=1, keepdims=True) / weights.sum()


def centered_squares(fidelities, weights):
    centered = fidelities - mean_by_edge(fidelities, weights)
    return float(np.sum(weights[None, :] * centered * centered))


def conditioned_side(tree, evidence, messages, u, omit):
    if u < tree.tips:
        return evidence[:, u, :]
    neighbors = [messages[v, u] for v in tree.neighbors[u] if v != omit]
    side = neighbors[0] * neighbors[1]
    if len(neighbors) == 3:
        side *= neighbors[2]
    return side


def partials(tree, observations, z, q, *, both):
    """Root log probabilities and normalized directed conditional messages."""
    data = np.eye(q)[observations]
    messages = {}
    logscale = np.zeros(len(observations))

    def transport(side, u, v, track_scale):
        f = z[tree.index[u, v], :, None]
        result = f * side + (1-f) * side.mean(axis=1, keepdims=True)
        norms = result.sum(axis=1)
        messages[u, v] = result / norms[:, None]
        if track_scale:
            logscale[:] += np.log(norms)

    for u in reversed(tree.order[1:]):
        v = tree.parent[u]
        transport(conditioned_side(tree, data, messages, u, v), u, v, True)
    root = tree.order[0]
    site_log = np.log(conditioned_side(tree, data, messages, root, -1).mean(axis=1)) + logscale

    if both:
        for u in tree.order:
            for v in tree.neighbors[u]:
                if v != tree.parent[u]:
                    transport(conditioned_side(tree, data, messages, u, v), u, v, False)
    return site_log, data, messages


def pair_coefficients(left, right, q):
    matched = np.sum(left * right, axis=1)
    random = left.sum(axis=1) * right.sum(axis=1) / q
    return matched, random


def posterior_matches(tree, observations, z, q):
    logp, data, messages = partials(tree, observations, z, q, both=True)
    post = np.empty_like(z)
    for e, (u, v) in enumerate(tree.edges):
        a, b = pair_coefficients(conditioned_side(tree, data, messages, u, v),
                                 conditioned_side(tree, data, messages, v, u), q)
        post[e] = a * (z[e] + (1-z[e])/q) / (z[e]*a + (1-z[e])*b)
    return logp, np.clip(post, 0, 1)


def blocks(size, width):
    for start in range(0, size, width):
        yield slice(start, min(start+width, size))


def objective(tree, observations, z, weights, q, gamma, block=512):
    total = 0.0
    for selection in blocks(len(observations), block):
        logp = partials(tree, observations[selection], z[:, selection], q, both=False)[0]
        total += float(weights[selection] @ logp)
    return total - gamma * centered_squares(z, weights)


def em_response(matches, mean, q, gamma, cap, rounds):
    """Bisection for the independent concave updates at a given mean."""
    low = np.zeros_like(matches)
    high = np.full_like(matches, cap)
    for _ in range(rounds):
        mid = (low+high) * 0.5
        derivative = ((q-1)*matches / (1+(q-1)*mid) - (1-matches) / (1-mid)
                      - 2*gamma*(mid-mean))
        rising = derivative > 0
        low = np.where(rising, mid, low)
        high = np.where(rising, high, mid)
    edge_low = (q-1)*matches - (1-matches) + 2*gamma*mean
    edge_high = ((q-1)*matches / (1+(q-1)*cap) - (1-matches) / (1-cap)
                 - 2*gamma*(cap-mean))
    mid = (low+high)*0.5
    return np.where(edge_low <= 0, 0, np.where(edge_high >= 0, cap, mid))


def auxiliary(matches, z, mean, q, gamma):
    return (matches * np.log1p((q-1)*z) + (1-matches) * np.log1p(-z)
            - gamma * (z-mean)**2)


def gem_step(tree, observations, z, weights, q, gamma, cap, rounds=22, block=512):
    """Blockwise generalized EM with the old exact weighted centers."""
    mean = mean_by_edge(z, weights)
    out = np.empty_like(z)
    initial_ll = 0.0
    for selection in blocks(len(observations), block):
        old = z[:, selection]
        logp, matches = posterior_matches(tree, observations[selection], old, q)
        f = em_response(matches, mean, q, gamma, cap, rounds)
        good = auxiliary(matches, f, mean, q, gamma) >= auxiliary(matches, old, mean, q, gamma)
        out[:, selection] = np.where(good, f, old)
        initial_ll += float(weights[selection] @ logp)
    return out, initial_ll - gamma * centered_squares(z, weights)


def exact_em_step(posterior, weights, q, gamma, cap, rounds=28):
    """Solve the concave M-step by bracketed edge means to finite precision."""
    lower = np.zeros((len(posterior), 1))
    upper = np.full_like(lower, cap)
    if gamma == 0:
        return np.clip((q*posterior-1)/(q-1), 0, cap)
    for _ in range(rounds):
        midpoint = (lower+upper)*0.5
        updated = em_response(posterior, midpoint, q, gamma, cap, rounds)
        rising = mean_by_edge(updated, weights) > midpoint
        lower = np.where(rising, midpoint, lower)
        upper = np.where(rising, upper, midpoint)
    return em_response(posterior, (lower+upper)*0.5, q, gamma, cap, rounds)


def affine_response(slopes, center, gamma, cap):
    linear = 1 + slopes*center
    root_gamma = np.sqrt(gamma)
    scaled = root_gamma * linear
    increment = (slopes / (scaled + np.hypot(scaled, np.sqrt(2)*slopes))) / root_gamma
    return np.clip(center+increment, 0, cap)


def affine_profile(slopes, weights, gamma, cap, rounds=35):
    """Profile a central edge with site likelihood proportional to 1 + slope*z."""
    if gamma == 0:
        updated = np.where(slopes > 0, cap, 0)
    else:
        low, high = np.zeros((len(slopes), 1)), np.full((len(slopes), 1), cap)
        for _ in range(rounds):
            m = (low+high)*0.5
            rising = mean_by_edge(affine_response(slopes, m, gamma, cap), weights) > m
            low = np.where(rising, m, low)
            high = np.where(rising, high, m)
        updated = affine_response(slopes, (low+high)*0.5, gamma, cap)
    mean = mean_by_edge(updated, weights)
    derivative = slopes/(1+slopes*updated) - 2*gamma*(updated-mean)
    gap = np.sum(weights*np.maximum(derivative*(cap-updated), -derivative*updated), axis=1)
    value = np.sum(weights*(np.log1p(slopes*updated)-gamma*(updated-mean)**2), axis=1)
    return updated, value, gap


PAIRINGS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))


def nni_profiles(tree, observations, z, weights, q, gamma, cap, block=512):
    """Conditionally maximize each center vector in each NNI resolution.

    The three reported deltas for an edge compare with the same incumbent.
    Gap values bound the remaining central-profile optimization error.
    """
    internal = [(e, u, v) for e, (u,v) in enumerate(tree.edges) if u >= tree.tips and v >= tree.tips]
    count = len(observations)
    slopes = np.empty((len(internal), 3, count))
    baseline_shift = np.zeros((len(internal), 3))
    for selection in blocks(count, block):
        old = z[:, selection]
        _, _, incoming = partials(tree, observations[selection], old, q, both=True)
        for i, (e, u, v) in enumerate(internal):
            sides = [incoming[w,u] for w in tree.neighbors[u] if w != v]
            sides += [incoming[w,v] for w in tree.neighbors[v] if w != u]
            for j, (a,b,c,d) in enumerate(PAIRINGS):
                shared, rand = pair_coefficients(sides[a]*sides[b], sides[c]*sides[d], q)
                coefficient = np.clip(shared/rand-1, -1, q-1)
                slopes[i,j,selection] = coefficient
                stable = np.log(rand)
                if j == 0:
                    fixed_log = stable + np.log1p(coefficient*old[e])
                baseline_shift[i,j] += float(weights[selection] @ (stable-fixed_log))

    flat, score, gap = affine_profile(slopes.reshape(-1, count), weights, gamma, cap)
    means = mean_by_edge(z, weights)
    for i, (e, _, _) in enumerate(internal):
        baseline_shift[i,:] += gamma*np.sum(weights*(z[e]-means[e,0])**2)
    return internal, flat.reshape(len(internal),3,count), score.reshape(-1,3)+baseline_shift, gap.reshape(-1,3)


def change_resolution(tree, z, e, resolution, new_center):
    """Transfer fidelities on the four shared splits when swapping two subtrees."""
    u, v = tree.edges[e]
    a, b = [w for w in tree.neighbors[u] if w != v]
    c, d = [w for w in tree.neighbors[v] if w != u]
    rows = [set(row) for row in tree.neighbors]
    mapping = {}
    if resolution:
        chosen = c if resolution == 1 else d
        for x, old, new in ((b,u,v), (chosen,v,u)):
            rows[x].remove(old)
            rows[old].remove(x)
            rows[x].add(new)
            rows[new].add(x)
            mapping[(x,new)] = mapping[(new,x)] = (x,old)
    result = Tree.build([sorted(row) for row in rows], tree.tips)
    values = np.stack([z[tree.index[mapping.get(edge, edge)]] for edge in result.edges])
    values[result.index[u,v]] = new_center
    return result, values


def simulate(tree, q, fidelities, rng):
    """Generate abstract integer-state observations on a fixed tree."""
    k = fidelities.shape[1]
    hidden = np.empty((len(tree.neighbors), k), dtype=np.int16)
    hidden[tree.order[0]] = rng.integers(q,size=k)
    for v in tree.order[1:]:
        u = tree.parent[v]
        copies = rng.random(k) < fidelities[tree.index[u,v]]
        hidden[v] = np.where(copies, hidden[u], rng.integers(q,size=k))
    return hidden[:tree.tips].T.copy()
