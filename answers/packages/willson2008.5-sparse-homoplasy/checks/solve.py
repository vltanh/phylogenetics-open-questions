"""Decode sparse normal-vertex homoplasy using repeated Willson markers."""

import json
import sys
from collections import Counter, defaultdict, deque
from itertools import combinations


def high_multiplicity_core(samples, tolerance):
    """Keep one site for each observed pattern occurring more than tolerance times."""
    patterns = defaultdict(list)
    sites = sorted(set().union(*samples.values()))
    ordered = sorted(samples)
    for site in sites:
        patterns[tuple(v for v in ordered if site in samples[v])].append(site)
    core = {sites[0] for sites in patterns.values() if len(sites) > tolerance}
    return {v: sites & core for v, sites in samples.items()}


def peel_clean_core(samples, root):
    """Willson's Theorem 4.1 peeling on a promised Simple Homoplasy core."""
    labels = dict(enumerate(sorted(samples)))
    root_id = next(v for v, label in labels.items() if label == root)
    active = {v: frozenset(samples[label]) for v, label in labels.items()}
    if active[root_id]:
        raise ValueError("input uses root-relative 0/1 characters")
    if len(active.values()) != len(set(active.values())):
        raise ValueError("clean core must distinguish observed vertices")
    next_id = len(active)
    arcs = set()
    while len(active) > 2:
        stem_witnesses = {
            x: [(a, b, active[x] - (active[a] | active[b]))
                for a, b in combinations((a for a in active if a != x), 2)]
            for x in active
        }
        positive = [(x, set.intersection(*(set(d) for _, _, d in witnesses)))
                    for x, witnesses in stem_witnesses.items()]
        peel = next(((x, d) for x, d in positive if d), None)
        if peel is not None:
            x, d = peel
            residual = active.pop(x) - d
            parent = next((u for u, genes in active.items() if genes == residual), None)
            if parent is None:
                parent = next_id
                next_id += 1
                active[parent] = residual
            arcs.add((parent, x))
            continue
        for x, witnesses in stem_witnesses.items():
            pairs = [(a, b) for a, b, d in witnesses if not d]
            if len(pairs) != 1:
                continue
            p, q = pairs[0]
            if root_id in (x, p, q) or not (active[p] - active[x] and active[q] - active[x]):
                continue
            arcs.update(((p, x), (q, x)))
            del active[x]
            break
        else:
            raise ValueError("no legal peel in the supplied core")
    arcs.update((root_id, v) for v in active if v != root_id)

    # Separating a positive hybrid inserts a temporary unsampled unary vertex.
    observed = set(labels)
    children = defaultdict(set)
    for u, v in arcs:
        children[u].add(v)
    for v in set(children) - observed:
        if len(children[v]) != 1:
            continue
        child = next(iter(children[v]))
        parents = {u for u, w in arcs if w == v}
        arcs.difference_update((u, v) for u in parents)
        arcs.remove((v, child))
        arcs.update((u, child) for u in parents)
        for u in parents:
            children[u].remove(v)
            children[u].add(child)
    return arcs, labels


def normal_witnesses(arcs, observed):
    children = defaultdict(list)
    indegree = Counter(v for _, v in arcs)
    vertices = observed | {u for edge in arcs for u in edge}
    for u, v in sorted(arcs):
        if indegree[v] == 1:
            children[u].append(v)
    parent = {c: v for v in children for c in children[v]}
    witness = {v: v for v in observed}
    queue = deque(sorted(observed))
    while queue:
        v = queue.popleft()
        if v in parent and parent[v] not in witness:
            witness[parent[v]] = witness[v]
            queue.append(parent[v])
    if witness.keys() != vertices:
        raise ValueError("a hidden vertex has no normal path to the observed base set")
    return {v: [witness[c] for c in children[v]] for v in vertices - observed}


def certify(ones, zeros, extra_gains, losses):
    zero = zeros > losses
    one = ones > extra_gains + 1
    if zero and one:
        raise ValueError("inconsistent mutation budgets on the normal paths")
    if zero:
        return 0
    if one:
        return 1
    return None


def decode_genomes(arcs, observed, sites, extra_gains, losses):
    """Observed genome ids are graph ids. Missing called states are recorded separately."""
    witnesses = normal_witnesses(arcs, set(observed))
    calls = {v: set(genome) for v, genome in observed.items()}
    unresolved = {}
    for v, branch_samples in witnesses.items():
        calls[v] = set()
        for site in sites:
            ones = sum(site in observed[a] for a in branch_samples)
            state = certify(ones, len(branch_samples) - ones, extra_gains, losses)
            if state is None:
                unresolved.setdefault(v, set()).add(site)
            elif state == 1:
                calls[v].add(site)
    return calls, unresolved


def reconstruct(samples, root, tolerance, extra_gains, losses, sites=None):
    if root not in samples or samples[root] or min(tolerance, extra_gains, losses) < 0:
        raise ValueError("invalid root, root-relative genomes, or mutation budgets")
    core = high_multiplicity_core(samples, tolerance)
    arcs, labels = peel_clean_core(core, root)
    observed = {v: samples[label] for v, label in labels.items()}
    present = set().union(*samples.values())
    if sites is None:
        sites = present
    elif not present <= set(sites):
        raise ValueError("a mutant column is missing from sites")
    calls, unresolved = decode_genomes(arcs, observed, sites, extra_gains, losses)
    return arcs, labels, calls, unresolved


if __name__ == "__main__":
    data = json.load(sys.stdin)
    arcs, labels, calls, unresolved = reconstruct(
        {name: set(sites) for name, sites in data["samples"].items()}, data["root"],
        data["exceptional_sites"], data["extra_gains"], data["losses"], data.get("sites"))
    print(json.dumps({"arcs": sorted(arcs), "labels": labels,
                      "genomes": {v: sorted(sites) for v, sites in calls.items()},
                      "unresolved": {v: sorted(sites) for v, sites in unresolved.items()}},
                     indent=2))
