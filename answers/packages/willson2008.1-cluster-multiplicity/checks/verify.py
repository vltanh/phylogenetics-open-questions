"""Exact topology and ancestral-state tests for the cluster multiplicity decoder."""

from collections import Counter, defaultdict
from itertools import combinations, product
import json


def neighbor_lists(size, arcs):
    parents = [[] for _ in range(size)]
    children = [[] for _ in range(size)]
    for a, b in arcs:
        parents[b].append(a)
        children[a].append(b)
    return parents, children


def geometry(size, arcs, samples):
    """Vertices are given in topological order, rooted at zero."""
    parents, children = neighbor_lists(size, arcs)
    if any(not ps for ps in parents[1:]):
        return None
    descendants = [frozenset() for _ in range(size)]
    witnesses = [None] * size
    for v in reversed(range(size)):
        descendants[v] = frozenset({v}).union(*(descendants[c] for c in children[v]))
        if v in samples:
            witnesses[v] = v
        else:
            witnesses[v] = next((witnesses[c] for c in children[v]
                                 if len(parents[c]) == 1 and witnesses[c] is not None), None)
    if (any(w is None for w in witnesses) or
            any(any(c in descendants[b] for b in children[a] if b != c) for a, c in arcs)):
        return None
    clusters = {frozenset(samples & d): v for v, d in enumerate(descendants)}
    assert len(clusters) == size
    return parents, children, descendants, witnesses, clusters


def feasible_sites(parents):
    """Enumerate legal single-origin states under SH1 through SH5 in topological order."""
    for origin in range(1, len(parents)):
        partial = [(0,)]
        for v in range(1, len(parents)):
            expanded = []
            for states in partial:
                if v == origin:
                    options = (1,)
                elif len(parents[v]) == 1:
                    options = (states[parents[v][0]],)
                elif origin in parents[v]:
                    options = (1,)
                elif any(states[p] for p in parents[v]):
                    options = (0, 1)
                else:
                    options = (0,)
                expanded.extend(states + (a,) for a in options)
            partial = expanded
        for site in partial:
            yield origin, site


def decode(positions, sample_set, bound):
    """Construct the candidate Hasse diagram and map every sampled label."""
    counts = Counter(positions)
    clusters = {cluster for cluster, multiplicity in counts.items()
                if cluster and multiplicity > bound}
    clusters.add(frozenset(sample_set))
    arcs = {(a, b) for a in clusters for b in clusters if b < a
            and not any(b < c < a for c in clusters)}
    labels = {}
    for x in sample_set:
        containing = [c for c in clusters if x in c]
        least = min(containing, key=len)
        if not all(least <= c for c in containing):
            raise ValueError("sample has no least cluster")
        labels[x] = least
    return clusters, arcs, labels


def recover_states(support, descendants, witnesses):
    """Recover one site's origin and states, with 0 denoting no character origin."""
    if not support:
        return 0, (0,) * len(descendants)
    origin = max(v for v, d in enumerate(descendants) if support <= d)
    return origin, tuple(int(v in descendants[origin] and witness in support)
                         for v, witness in enumerate(witnesses))


def recognize(positions, sample_set, root, bound):
    """Return the topology and all site states, or reject the model."""
    if type(bound) is not int or bound < 0:
        return None
    positions = [frozenset(support) for support in positions]
    if root not in sample_set or any(root in s or not s <= sample_set for s in positions):
        return None
    try:
        clusters, arcs, labels = decode(positions, sample_set, bound)
    except ValueError:
        return None
    if labels[root] != sample_set or len(set(labels.values())) != len(sample_set):
        return None
    ordered = sorted(clusters, key=lambda c: (-len(c), tuple(sorted(c))))
    index = {c: i for i, c in enumerate(ordered)}
    edges = [(index[a], index[b]) for a, b in arcs]
    samples = {index[c] for c in labels.values()}
    model = geometry(len(ordered), edges, samples)
    if model is None:
        return None
    parents, children, descendants, witnesses, _ = model
    if any(len(children[v]) <= 1 and v not in samples for v in range(len(ordered))):
        return None
    recovered = []
    for support in positions:
        translated = frozenset(index[labels[x]] for x in support)
        origin, states = recover_states(translated, descendants, witnesses)
        if not translated:
            recovered.append(states)
            continue
        if any(translated <= d and origin not in d for d in descendants):
            return None
        for v in range(1, len(ordered)):
            if v == origin:
                if not states[v]:
                    return None
            elif len(parents[v]) == 1:
                if states[v] != states[parents[v][0]]:
                    return None
            elif ((states[v] and not any(states[p] for p in parents[v])) or
                  (origin in parents[v] and not states[v])):
                return None
        recovered.append(states)
    return ordered, arcs, labels, recovered


def inspect(size, arcs, samples):
    shape = geometry(size, arcs, samples)
    if shape is None:
        return None
    parents, _, descendants, witnesses, clusters = shape
    by_vertex = {v: c for c, v in clusters.items()}
    expected_arcs = {(by_vertex[a], by_vertex[b]) for a, b in arcs}
    possible = defaultdict(set)
    count = 0
    for origin, states in feasible_sites(parents):
        support = frozenset(x for x in samples if states[x])
        assert recover_states(support, descendants, witnesses) == (origin, states)
        possible[support].add(origin)
        count += 1
    for bound in range(3):
        markers = [c for c in clusters if clusters[c] != 0 for _ in range(bound + 1)]
        markers += [c for c in possible if c not in clusters for _ in range(bound)]
        decoded, reconstructed_arcs, labels = decode(markers, samples, bound)
        assert decoded == clusters.keys() and reconstructed_arcs == expected_arcs
        assert labels == {x: by_vertex[x] for x in samples}
        fit = recognize(markers, samples, 0, bound)
        assert fit is not None and set(fit[0]) == decoded and fit[1] == reconstructed_arcs
    return count, len(possible), sum(c not in clusters for c in possible)


def example():
    names = 'r u v w p q s e f a b c h g'.split()
    pairs = 'ru rv rw up vq ws ue ve vf wf pa qb sc ph qh pg sg'.split()
    arcs = [(names.index(a), names.index(b)) for a, b in pairs]
    samples = {names.index(a) for a in 'r e f a b c h g'.split()}
    parents, _, descendants, witnesses, clusters = geometry(len(names), arcs, samples)
    origin = names.index('u')
    # Carry the marker everywhere reachable from u except at its distant hybrid h.
    states = tuple(int(v in descendants[origin] and names[v] != 'h') for v in range(len(names)))
    assert (origin, states) in set(feasible_sites(parents))
    support = frozenset(x for x in samples if states[x])
    assert support not in clusters and recover_states(support, descendants, witnesses) == (origin, states)
    return inspect(len(names), arcs, samples)


def sharpness_example():
    shared = [(0, 1), (1, 2), (1, 3), (3, 4), (3, 5)]
    samples = {0, 2, 4, 5}
    realized = []
    for hybrid in (4, 5):
        p, _, _, _, clusters = geometry(6, shared + [(2, hybrid)], samples)
        possible = {frozenset(x for x in samples if vals[x])
                    for _, vals in feasible_sites(p)}
        true = {cluster for cluster, v in clusters.items() if v}
        realized.append((true, possible))
    (first, s_first), (second, s_second) = realized
    assert first != second and first | second <= s_first & s_second
    for bound in range(1, 7):
        ambiguous = [s for s in first | second for _ in range(bound)]
        assert all(Counter(ambiguous)[s] == bound for s in first | second)
        assert recognize(ambiguous, samples, 0, bound) is None
    return len(first | second)


def verify():
    networks = sites = tested_panels = 0
    for size in range(2, 7):
        choices = list(combinations(range(size), 2))
        for selected in product((False, True), repeat=len(choices)):
            arcs = [edge for edge, accepted in zip(choices, selected) if accepted]
            _, children = neighbor_lists(size, arcs)
            base = {v for v in range(size) if v == 0 or len(children[v]) <= 1}
            test = inspect(size, arcs, base)
            if test is None:
                continue
            networks += 1
            sites += test[0]
            tested_panels += 3
    site_count, support_count, false_support_count = example()
    return {'normal_networks_size_2_to_6': networks, 'one_site_histories': sites,
            'threshold_panels': tested_panels,
            'sharpness_observed_patterns': sharpness_example(),
            'layered_example_histories': site_count,
            'layered_example_distinct_supports': support_count,
            'layered_example_false_supports': false_support_count}


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2, sort_keys=True))
