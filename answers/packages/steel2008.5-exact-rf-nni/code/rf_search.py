"""Exact Steel–Rodrigo RF scores using rational q = exp(-2 beta).

Trees are undirected adjacency maps. Leaves have nonnegative integer IDs,
internal vertices have negative IDs, and all internal vertices have degree 3.
"""
from functools import lru_cache
from fractions import Fraction
from math import prod


def oriented_values(tree, combine):
    """Evaluate a directed-edge message in each direction by two tree sweeps."""
    root = next(iter(tree))
    parent = {root: None}
    order = [root]
    for v in order:
        for u in tree[v]:
            if u != parent[v]:
                parent[u] = v
                order.append(u)

    values = {}
    for v in reversed(order[1:]):
        u = parent[v]
        values[v, u] = combine(v, [values[w, v] for w in tree[v] if w != u])
    for v in order:
        for u in tree[v]:
            if u != parent[v]:
                values[v, u] = combine(v, [values[w, v] for w in tree[v] if w != u])
    return values, root


@lru_cache(maxsize=None)
def moment_weights(degree):
    """Lagrange weights for closure L(z^j) = (2j-1)!! at z = 0, ..., degree."""
    moments = [1]
    for j in range(1, degree + 1):
        moments.append((2 * j - 1) * moments[-1])
    nodes = range(degree + 1)
    polynomial = [1]
    for node in nodes:
        next_poly = [0] * (len(polynomial) + 1)
        for i, coefficient in enumerate(polynomial):
            next_poly[i] -= node * coefficient
            next_poly[i + 1] += coefficient
        polynomial = next_poly
    weights = []
    for node in nodes:
        quotient = [0] * (degree + 1)
        quotient[-1] = polynomial[-1]
        for i in reversed(range(degree)):
            quotient[i] = polynomial[i + 1] + node * quotient[i + 1]
        denominator = prod(node - other for other in nodes if other != node)
        weights.append(Fraction(sum(a * b for a, b in zip(quotient, moments)), denominator))
    return tuple(weights)


def split_key(side, full):
    return min(side, full ^ side)


def sides(tree, masks):
    result, _ = oriented_values(tree, lambda v, incoming: masks[v] if v >= 0 else sum(incoming))
    return result


def internal_splits(tree, masks):
    full = sum(masks.values())
    return {split_key(mask, full) for (v, u), mask in sides(tree, masks).items()
            if v < u < 0}


def nni_normalizers(tree, q):
    """Return the current Z and both alternative Z values at each internal edge."""
    q = Fraction(q)
    if not 0 < q <= 1:
        raise ValueError("q must satisfy 0 < q <= 1")
    skeleton = {v: sorted(u for u in adjacent if u < 0)
                for v, adjacent in tree.items() if v < 0}
    size = len(skeleton)
    nodes = tuple(range(size + 1))
    weights = moment_weights(size)
    x = 1 / q - 1

    def close(samples):
        return sum(weight * value for weight, value in zip(weights, samples))

    def rooted(incoming):
        if not incoming:
            return nodes
        return tuple(z * prod(point) for z, point in zip(nodes, zip(*incoming)))

    def attach(_, incoming):
        message = rooted(incoming)
        cut = x * close(message)
        return tuple(value + cut for value in message)

    messages, root = oriented_values(skeleton, attach)
    current = close(rooted([messages[w, root] for w in skeleton[root]]))
    unit = (1,) * len(nodes)
    scale = q ** (size - 1)

    def closure_pair(a, b):
        return sum(weight * z * p * r for weight, z, p, r in zip(weights, nodes, a, b))

    changes = {}
    for u, adjacent in skeleton.items():
        for v in adjacent:
            if not u < v:
                continue
            a, b = sorted(tree[u] - {v})
            c, d = sorted(tree[v] - {u})
            A = messages[a, u] if a < 0 else unit
            B = messages[b, u] if b < 0 else unit
            C = messages[c, v] if c < 0 else unit
            D = messages[d, v] if d < 0 else unit
            old_cut = closure_pair(A, B) * closure_pair(C, D)
            new_cut_1 = closure_pair(A, C) * closure_pair(B, D)
            new_cut_2 = closure_pair(A, D) * closure_pair(B, C)
            changes[u, v, b, c] = scale * (current + x * (new_cut_1 - old_cut))
            changes[u, v, b, d] = scale * (current + x * (new_cut_2 - old_cut))
    return scale * current, changes


def restrict(tree, kept):
    """Prune and suppress, retaining each surviving edge's original first steps."""
    trimmed = {v: set(adjacent) for v, adjacent in tree.items()}
    first = {(v, u): u for v in tree for u in tree[v]}
    queue = [v for v in trimmed if v >= 0 and v not in kept]
    for v in queue:
        if v not in trimmed or len(trimmed[v]) != 1 or v in kept:
            continue
        u = trimmed[v].pop()
        trimmed[u].remove(v)
        del trimmed[v], first[v, u], first[u, v]
        if len(trimmed[u]) == 1 and u not in kept:
            queue.append(u)
    for v in list(trimmed):
        if v >= 0 or len(trimmed[v]) != 2:
            continue
        a, b = sorted(trimmed[v])
        first[a, b] = first.pop((a, v))
        first[b, a] = first.pop((b, v))
        del first[v, a], first[v, b], trimmed[v]
        trimmed[a].remove(v)
        trimmed[b].remove(v)
        trimmed[a].add(b)
        trimmed[b].add(a)
    return trimmed, first


def apply_nni(tree, move):
    u, v, b, c = move
    changed = {node: set(adjacent) for node, adjacent in tree.items()}
    for parent, child, replacement in ((u, b, c), (v, c, b), (b, u, v), (c, v, u)):
        changed[parent].remove(child)
        changed[parent].add(replacement)
    return changed


def nni_gains(tree, inputs):
    """Likelihood ratios for all NNI moves on the supertree with fixed input q values."""
    gains = {}
    for u in tree:
        for v in tree[u]:
            if u < v < 0:
                b = max(tree[u] - {v})
                for c in tree[v] - {u}:
                    gains[u, v, b, c] = Fraction(1)
    for observed, q in inputs:
        q = Fraction(q)
        kept = {v for v in observed if v >= 0}
        if len(kept) < 4:
            continue
        induced, first = restrict(tree, kept)
        Z, alternatives = nni_normalizers(induced, q)
        masks = {v: 1 << j for j, v in enumerate(sorted(kept))}
        full = sum(masks.values())
        observed_splits = internal_splits(observed, masks)
        branch = sides(induced, masks)
        for (u, v, b, c), next_Z in alternatives.items():
            if v not in tree[u]:
                continue
            a = next(w for w in induced[u] if w not in (v, b))
            old_split = split_key(branch[a, u] | branch[b, u], full)
            new_split = split_key(branch[a, u] | branch[c, v], full)
            exponent = int(old_split in observed_splits) - int(new_split in observed_splits)
            left_a, left_b = sorted(tree[u] - {v})
            v_neighbor = first[v, c]
            if first[u, a] != left_a:
                v_neighbor = next(w for w in tree[v] if w not in (u, v_neighbor))
            gains[u, v, left_b, v_neighbor] *= q**exponent * Z / next_Z
    return gains


def climb(tree, inputs):
    """Return an exact NNI-local maximizer, choosing the best strict improvement."""
    inputs = tuple(inputs)
    while True:
        gains = nni_gains(tree, inputs)
        if not gains:
            return tree
        move = max(sorted(gains), key=gains.__getitem__)
        if gains[move] <= 1:
            return tree
        tree = apply_nni(tree, move)
