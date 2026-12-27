"""Recover a time-consistent network from noisy binary sample rows."""

import json
import sys
from collections import Counter, defaultdict, deque


def high_multiplicity_core(samples, tolerance):
    """Keep one site for each observed pattern occurring more than tolerance times."""
    patterns = defaultdict(list)
    sites = sorted(set().union(*samples.values()))
    ordered = sorted(samples)
    for site in sites:
        patterns[tuple(v for v in ordered if site in samples[v])].append(site)
    core = {sites[0] for sites in patterns.values() if len(sites) > tolerance}
    return {v: sites & core for v, sites in samples.items()}


def supports(active, tolerance):
    """Find private sites and partners that share enough sites exclusively."""
    carriers = defaultdict(list)
    for x, row in active.items():
        for i in row:
            carriers[i].append(x)
    private = defaultdict(set)
    pair = Counter()
    for i, a in carriers.items():
        if len(a) == 1:
            private[a[0]].add(i)
        elif len(a) == 2:
            pair[tuple(a)] += 1
    partners = defaultdict(list)
    for (p, q), count in pair.items():
        if count > tolerance:
            partners[p].append(q)
            partners[q].append(p)
    return private, partners


def suppress_proxies(arcs, labels):
    """Suppress the temporary vertices used when stripping positive hybrids."""
    children = defaultdict(set)
    parents = defaultdict(set)
    for u, v in arcs:
        children[u].add(v)
        parents[v].add(u)
    for u in children.keys() - labels.keys():
        if len(children[u]) != 1:
            continue
        v, = children[u]
        arcs.remove((u, v))
        parents[v].remove(u)
        for p in parents[u]:
            arcs.remove((p, u))
            arcs.add((p, v))
            children[p].remove(u)
            children[p].add(v)
            parents[v].add(p)
    return arcs


def peel(samples, root, tolerance):
    """Peel on the promised branching domain with an unknown bad-site set."""
    if root not in samples or type(tolerance) is not int or tolerance < 0:
        raise ValueError("expected a sampled root and a nonnegative integer budget")
    if len(samples[root]) > tolerance:
        raise ValueError("too many nonzero root sites for this corruption budget")
    labels = dict(enumerate(sorted(samples)))
    active = {v: frozenset(samples[name]) for v, name in labels.items()}
    for v in active:
        for u in range(v):
            if len(active[u] ^ active[v]) <= tolerance:
                raise ValueError("sample rows violate the required separation")
    next_id = len(active)
    arcs = set()
    while len(active) > 1:
        private, partners = supports(active, tolerance)
        positive = next((x for x in active if len(private[x]) > tolerance), None)
        if positive is not None:
            residual = active.pop(positive) - private[positive]
            matches = [v for v, row in active.items() if len(row ^ residual) <= tolerance]
            if not matches:
                parent = next_id
                next_id += 1
                active[parent] = residual
            elif len(matches) == 1:
                parent, = matches
            else:
                raise ValueError("ambiguous residual profile")
            arcs.add((parent, positive))
            continue
        for x in active:
            if len(partners[x]) != 2:
                continue
            p, q = partners[x]
            if min(len(active[p] - active[x]), len(active[q] - active[x])) > tolerance:
                arcs.update(((p, x), (q, x)))
                del active[x]
                break
        else:
            raise ValueError("no certified terminal move")
    return suppress_proxies(arcs, labels), labels


def peel_clean_core(samples, root):
    """Recover a network from a clean witness panel."""
    return peel(samples, root, 0)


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


def reconstruct(samples, root, tolerance, extra_gains, losses, sites=None, method="direct"):
    if any(type(v) is not int or v < 0 for v in (tolerance, extra_gains, losses)):
        raise ValueError("mutation budgets must be nonnegative integers")
    if root not in samples or samples[root]:
        raise ValueError("expected a sampled root with a zero genome")
    if method == "direct":
        arcs, labels = peel(samples, root, tolerance)
    elif method == "frequent":
        arcs, labels = peel_clean_core(high_multiplicity_core(samples, tolerance), root)
    else:
        raise ValueError("choose the direct or frequent method")
    observed = {v: samples[label] for v, label in labels.items()}
    present = set().union(*samples.values())
    sites = present if sites is None else set(sites)
    if not present <= sites:
        raise ValueError("a mutant column is missing from sites")
    calls, unresolved = decode_genomes(arcs, observed, sites, extra_gains, losses)
    return arcs, labels, calls, unresolved


if __name__ == "__main__":
    data = json.load(sys.stdin)
    arcs, labels, calls, unresolved = reconstruct(
        {name: set(sites) for name, sites in data["samples"].items()}, data["root"],
        data["exceptional_sites"], data["extra_gains"], data["losses"], data.get("sites"),
        data.get("method", "direct"))
    print(json.dumps({"arcs": sorted(arcs), "labels": labels,
                      "genomes": {v: sorted(sites) for v, sites in calls.items()},
                      "unresolved": {v: sorted(sites) for v, sites in unresolved.items()}},
                     indent=2))
