"""Neighbor-Net ordering and circular split fitting for complete subtree tables."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations
from math import comb
import json
from pathlib import Path


def pair(i, j):
    return (i, j) if i < j else (j, i)


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit


def mask_of(taxa):
    return sum(1 << taxon for taxon in taxa)


def canonical(mask, full):
    return min(mask, full ^ mask)


def crosses(subset, split):
    return bool(subset & split and subset & ~split)


def project(n, distances):
    result = dict.fromkeys(combinations(range(n), 2), Q(0))
    for subset, distance in distances.items():
        for edge in combinations(members(subset), 2):
            result[edge] += Q(distance)
    return result


def neighbor_net_order(n, distances):
    """Exact implementation of Bryant--Moulton--Spillner's FINDORDERING.

    Uses the two selection scores and the 1/3,1/3,1/3 reduction in
    Fig. 2 and equations (1)--(4), https://doi.org/10.1186/1748-7188-2-8.
    Branch lengths are deliberately left to the subtree-diversity fit.
    """
    d = {edge: Q(value) for edge, value in distances.items()}
    clusters = [(i,) for i in range(n)]
    reductions = []
    next_label = n
    active_count = n
    while active_count > 3:
        reducible = next((i for i, cluster in enumerate(clusters) if len(cluster) >= 3), None)
        if reducible is not None:
            x, y, z, *tail = clusters[reducible]
            u, v = next_label, next_label+1
            next_label += 2
            new_d = {edge: distance for edge, distance in d.items()
                     if not (x in edge or y in edge or z in edge)}
            for a in (label for cluster in clusters for label in cluster if label not in (x, y, z)):
                new_d[pair(u, a)] = (2*d[pair(x, a)]+d[pair(y, a)])/3
                new_d[pair(v, a)] = (d[pair(y, a)]+2*d[pair(z, a)])/3
            new_d[u, v] = (d[pair(x, y)]+d[pair(x, z)]+d[pair(y, z)])/3
            d = new_d
            clusters[reducible] = (u, v, *tail)
            reductions.append((u, v, (x, y, z)))
            active_count -= 1
            continue

        cluster_indices = tuple(combinations(range(len(clusters)), 2))
        average_distance = {}
        totals = [Q(0)]*len(clusters)
        for i, j in cluster_indices:
            left, right = clusters[i], clusters[j]
            distance = sum(d[pair(a, b)] for a in left for b in right)/(len(left)*len(right))
            average_distance[i, j] = distance
            totals[i] += distance
            totals[j] += distance
        i, j = min(cluster_indices, key=lambda e:
                   ((len(clusters)-2)*average_distance[e]-totals[e[0]]-totals[e[1]], e))
        left, right = clusters[i], clusters[j]
        endpoints = left+right
        other = [cluster for k, cluster in enumerate(clusters) if k not in (i, j)]
        endpoint_totals = {
            a: sum(d[pair(a, b)] for b in endpoints if b != a)
            + sum(sum(d[pair(a, b)] for b in cluster)/len(cluster) for cluster in other)
            for a in endpoints
        }
        x, y = min(((a, b) for a in left for b in right), key=lambda e:
                   ((len(clusters)+len(endpoints)-4)*d[pair(*e)]
                    -endpoint_totals[e[0]]-endpoint_totals[e[1]], e))
        clusters[i] = (left if left[-1] == x else left[::-1]) + (
            right if right[0] == y else right[::-1])
        clusters.pop(j)
    order = [a for cluster in clusters for a in cluster]
    for u, v, triple in reversed(reductions):
        i, j = order.index(u), order.index(v)
        assert abs(i-j) == 1
        order[min(i, j):max(i, j)+1] = triple if i < j else triple[::-1]
    return tuple(order)


def ordered_splits(order):
    """Sorted gap pairs with a bit mask representing the intervening arc."""
    prefix = [0]
    for a in order:
        prefix.append(prefix[-1] ^ (1 << a))
    return [(i, j, prefix[j+1] ^ prefix[i+1])
            for i, j in combinations(range(len(order)), 2)]


def binomial(a, b):
    return comb(a, b) if a >= b >= 0 else 0


def multiplier(n, m, size):
    return Q(binomial(size-2, m-2)+binomial(n-size-2, m-2), 2)


def undo_projection(m, order, projected):
    """Decode the weights of the visible splits and canonical pendants."""
    n = len(order)
    full = (1 << n)-1
    t = {}
    internal = {}
    correction = [Q(0)]*(n+1)
    constant_correction = Q(0)
    total_slots = comb(n-2, m-2)

    def distance(a, b):
        return Q(0) if a == b else projected[pair(a, b)]

    for i, j, mask in ordered_splits(order):
        a, aa = order[i], order[(i+1) % n]
        b, bb = order[j], order[(j+1) % n]
        value = (distance(a, b)+distance(aa, bb)-distance(a, bb)-distance(aa, b))/2
        size = j-i
        if size == 1 or size == n-1:
            t[aa if size == 1 else a] = value
            continue
        factor = multiplier(n, m, size)
        if factor and value:
            weight = value/factor
            internal[canonical(mask, full)] = weight
            outside = Q(total_slots-binomial(n-size-2, m-2), 2)
            inside = Q(total_slots-binomial(size-2, m-2), 2)
            constant_correction += weight*outside
            correction[i+1] += weight*(inside-outside)
            correction[j+1] -= weight*(inside-outside)

    residuals = {}
    running = constant_correction
    for i, taxon in enumerate(order):
        running += correction[i]
        residuals[taxon] = t[taxon]-running
    scale = comb(n-3, m-2)
    common = Q(total_slots-scale, 2)
    total_pendant = sum(residuals.values())/(scale+n*common)
    result = dict(internal)
    for taxon, residual in residuals.items():
        recovered = (residual-common*total_pendant)/scale
        if recovered:
            result[canonical(1 << taxon, full)] = recovered
    return result


def values_for_order(order, m, weights):
    """Evaluate all original m-entries using precomputed circular gap sums."""
    n = len(order)
    full = (1 << n)-1
    gaps = [[Q(0)]*n for _ in order]
    masks = [1 << a for a in order]
    for size in range(1, n):
        for i, part in enumerate(masks):
            gaps[i][size] = (
                gaps[(i+1) % n][size-1]+gaps[i][size-1]
                -(gaps[(i+1) % n][size-2] if size > 1 else 0)
                +weights.get(canonical(part, full), Q(0))
            )
        if size < n-1:
            for i in range(n):
                masks[i] |= 1 << order[(i+size) % n]

    total = sum(weights.values())
    for group in combinations(range(n), m):
        cyclic_next = (*group[1:], group[0]+n)
        missing = sum(gaps[(a+1) % n][b-a-1] for a, b in zip(group, cyclic_next))
        yield mask_of(order[i] for i in group), total-missing


def validate(n, m, distances):
    if not 2 <= m < n or n < 4:
        raise ValueError("require n >= 4 and 2 <= m < n")
    if len(distances) != comb(n, m) or any(mask <= 0 or mask >= (1 << n)
                                          or mask.bit_count() != m for mask in distances):
        raise ValueError("provide one entry for every m-taxon subset")


def reconstruct(n, m, distances, order=None):
    """Return a certified exact circular representation, or raise ValueError."""
    validate(n, m, distances)
    projected = project(n, distances)
    if order is None:
        order = neighbor_net_order(n, projected)
    elif sorted(order) != list(range(n)):
        raise ValueError("order must be a permutation of the taxa")
    weights = undo_projection(m, order, projected)
    if any(weight < 0 for weight in weights.values()):
        raise ValueError("the selected order gives a negative canonical split weight")
    if any(value != Q(distances[subset])
           for subset, value in values_for_order(order, m, weights)):
        raise ValueError("the selected order does not represent the original m-table")
    return order, weights


def fit_noisy(n, m, distances, tolerance=1e-9, sweeps=10000):
    """Fit canonical nonnegative weights on the projected Neighbor-Net order.

    The fit uses coordinate descent on the original subtree table. It returns
    the maximum absolute KKT violation along with the iterate.
    """
    validate(n, m, distances)
    if tolerance <= 0 or sweeps < 1:
        raise ValueError("use positive convergence tolerance and sweep limit")
    projected = project(n, distances)
    order = neighbor_net_order(n, projected)
    full = (1 << n)-1
    columns = [(canonical(split, full), [i for i, subset in enumerate(distances) if crosses(subset, split)])
               for a, b, split in ordered_splits(order)
               if b-a in (1, n-1) or multiplier(n, m, b-a)]
    guess = undo_projection(m, order, projected)
    weights = [max(0.0, float(guess.get(split, 0))) for split, _ in columns]
    residual = [-float(value) for value in distances.values()]
    for (_, indices), weight in zip(columns, weights):
        for i in indices:
            residual[i] += weight
    for _ in range(sweeps):
        for j, (_, indices) in enumerate(columns):
            gradient = sum(residual[i] for i in indices)
            old = weights[j]
            weights[j] = max(0.0, old-gradient/len(indices))
            delta = weights[j]-old
            if delta:
                for i in indices:
                    residual[i] += delta
        gradients = [sum(residual[i] for i in indices) for _, indices in columns]
        violation = max(abs(g) if w > 0 else max(0.0, -g) for w, g in zip(weights, gradients))
        if violation <= tolerance:
            break
    return order, {split: w for (split, _), w in zip(columns, weights) if w}, violation


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON with n, m and rows [taxon list, weight]")
    parser.add_argument("--noisy", action="store_true", help="fit original table by NNLS")
    args = parser.parse_args()
    raw = json.loads(args.input.read_text(), parse_float=Q)
    n, m = raw["n"], raw["m"]
    table = {}
    for taxa, value in raw["rows"]:
        if len(taxa) != m or len(set(taxa)) != m or not all(0 <= t < n for t in taxa):
            parser.error("each row must name m distinct taxa in range")
        subset = mask_of(taxa)
        if subset in table:
            parser.error("duplicate m-subset")
        table[subset] = Q(str(value))
    try:
        if args.noisy:
            order, weights, residual = fit_noisy(n, m, table)
            report = {"max_kkt_violation": residual, "converged": residual <= 1e-9}
        else:
            order, weights = reconstruct(n, m, table)
            report = {"exact": True}
    except ValueError as error:
        parser.error(str(error))
    report["order"] = order
    report["weights"] = [[list(members(split)), str(weight)] for split, weight in sorted(weights.items())]
    print(json.dumps(report, indent=2))
