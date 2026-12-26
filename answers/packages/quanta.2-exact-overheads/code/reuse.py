"""Offline scheduler and exact logical packing for reusable clique slots."""
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Job:
    variables: tuple
    qubo: dict


def next_fit(jobs, capacity):
    """Partition one ready frontier. Oversize jobs use a separate solver."""
    if capacity <= 0:
        raise ValueError("Capacity must be positive.")
    batches, oversize = [], []
    batch = []
    used = 0
    for name, job in jobs:
        size = len(job.variables)
        if not size:
            raise ValueError("Each job must use at least one variable.")
        if size > capacity:
            oversize.append((name, job))
            continue
        if used + size > capacity:
            batches.append(batch)
            batch, used = [], 0
        batch.append((name, job))
        used += size
    if batch:
        batches.append(batch)
    return batches, oversize


def pack(batch, scales=None):
    """A direct sum of independent signed QUBOs with optional positive scales."""
    coefficients = {}
    slots = {}
    cursor = 0
    scales = scales if scales is not None else {}
    for name, job in batch:
        if name in slots or len(set(job.variables)) != len(job.variables):
            raise ValueError("Job names and within-job variables must be distinct.")
        slot = {v: cursor + i for i, v in enumerate(job.variables)}
        scale = Fraction(scales.get(name, 1))
        if scale <= 0:
            raise ValueError("Every job scale must be positive.")
        for index in slot.values():
            coefficients[index, index] = 0
        for (u, v), value in job.qubo.items():
            x, y = sorted((slot[u], slot[v]))
            coefficients[x, y] = coefficients.get((x, y), 0) + scale * value
        slots[name] = slot
        cursor += len(slot)
    return coefficients, slots


def energy(coefficients, assignment):
    return sum(value * assignment[u] * assignment[v] for (u, v), value in coefficients.items())


def decode(job, slot, samples, min_side=2):
    """Match the native local validity filter and choose by the local energy."""
    best = None
    best_energy = None
    for sample in samples:
        candidate = {v: sample[slot[v]] for v in job.variables}
        ones = sum(candidate.values())
        if not min_side <= ones <= len(job.variables) - min_side:
            continue
        value = energy(job.qubo, candidate)
        if best_energy is None or value < best_energy:
            best, best_energy = candidate, value
    return best, best_energy


def encode_chains(logical, chains, links, penalty):
    """One exact physical QUBO given connected disjoint chains and a link per coupling.

    The caller chooses one representative qubit per chain by its iteration order.
    The claimed exact-ground-state guarantee uses penalty > sum(abs(logical)).
    """
    logical_total = sum(abs(value) for value in logical.values())
    if penalty <= logical_total:
        raise ValueError("Use a single-break penalty above the coefficient range bound.")
    occupied = set()
    members = {}
    for label, (representative, tree_edges) in chains.items():
        vertices = {representative}
        for u, v in tree_edges:
            vertices.update((u, v))
        if occupied & vertices:
            raise ValueError("Chains must be disjoint.")
        reached = {representative}
        for _ in tree_edges:
            for u, v in tree_edges:
                if u in reached or v in reached:
                    reached.update((u, v))
        if reached != vertices:
            raise ValueError("Each branch set needs connected chain edges.")
        members[label] = vertices
        occupied |= vertices
    physical = {(v, v): 0 for v in occupied}

    def increment(u, v, val):
        pair = tuple(sorted((u, v)))
        physical[pair] = physical.get(pair, 0) + val

    for u, (_, edges) in chains.items():
        for a, b in edges:
            increment(a, a, penalty)
            increment(b, b, penalty)
            increment(a, b, -2 * penalty)
    for (u, v), value in logical.items():
        if u == v:
            representative, _ = chains[u]
            increment(representative, representative, value)
        elif value:
            a, b = links[u, v]
            if a not in members[u] or b not in members[v]:
                raise ValueError("A coupler must connect the requested branch sets.")
            increment(a, b, value)
    return physical
