"""Exact one-representative multicopy quartets and separation distances."""

from collections import Counter
from fractions import Fraction
from itertools import combinations


def pair(x, y):
    return (x, y) if x < y else (y, x)


def rooted_walk(graph, start):
    parent = {start: None}
    order = [start]
    for v in order:
        for u in graph[v]:
            if u != parent[v]:
                parent[u] = v
                order.append(u)
    return order, parent


def node_profiles(graph, leaves, species):
    """Get normalized mass vectors on the incident arms of every internal node."""
    index = {s: i for i, s in enumerate(species)}
    multiplicity = Counter(leaves.values())
    order, parent = rooted_walk(graph, next(iter(graph)))
    below = {}
    for v in reversed(order):
        vector = [0] * len(species)
        if v in leaves:
            species_label = leaves[v]
            if species_label in index:
                vector[index[species_label]] = Fraction(1, multiplicity[species_label])
        for u in graph[v]:
            if u != parent[v]:
                vector = [a + b for a, b in zip(vector, below[u])]
        below[v] = vector
    for v in order:
        if v not in leaves:
            yield [below[u] if u != parent[v] else [1 - x for x in below[v]] for u in graph[v]]


def separation_matrix(graph, leaves):
    """Exact expected STEQ separation counts after sampling one copy of each species."""
    species = sorted(set(leaves.values()))
    n = len(species)
    pairs = list(combinations(range(n), 2))
    output = {(species[s], species[t]): Fraction(0) for s, t in pairs}
    for arms in node_profiles(graph, leaves, species):
        for first, second in combinations(arms, 2):
            beta = [1 - a - b for a, b in zip(first, second)]
            total = sum(beta)
            square = sum(x * x for x in beta)
            for s, t in pairs:
                focal = first[s] * second[t] + first[t] * second[s]
                if focal:
                    remain = total - beta[s] - beta[t]
                    witness = remain * (n - 3 - remain) + square - beta[s] ** 2 - beta[t] ** 2
                    output[species[s], species[t]] += focal * witness / 2
    return output


def mean_separation(loci):
    """Average per-locus multicopy distances over loci containing each focal pair."""
    total, occupied = Counter(), Counter()
    for graph, leaves in loci:
        distances = separation_matrix(graph, leaves)
        for key, value in distances.items():
            total[key] += value
            occupied[key] += 1
    return {key: value / occupied[key] for key, value in total.items()}


def topologies(taxa):
    a, b, c, d = taxa
    return (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))


def quartet_profile(graph, leaves, taxa):
    """Return all three exact copy-normalized quartet probabilities, or None."""
    taxa = tuple(taxa)
    selected = set(taxa)
    if len(taxa) != 4 or len(selected) != 4:
        raise ValueError("a quartet requires four distinct species")
    if not selected <= set(leaves.values()):
        return None
    result = [Fraction(0)] * 3
    oriented = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))
    for arms in node_profiles(graph, leaves, taxa):
        for i, (a, b, c, d) in enumerate(oriented):
            dot_ab = sum(row[a] * row[b] for row in arms)
            dot_cd = sum(row[c] * row[d] for row in arms)
            partial = Fraction(0)
            for row in arms:
                ab, cd = row[a] * row[b], row[c] * row[d]
                partial += ab * ((1 - row[c]) * (1 - row[d]) - dot_cd + cd)
                partial += cd * ((1 - row[a]) * (1 - row[b]) - dot_ab + ab)
            result[i] += partial / 2
    return tuple(result)


def modal_quartet(read_loci, taxa):
    """Conditional average over covered loci, with deterministic modal ties."""
    taxa = tuple(taxa)
    totals = [0, 0, 0]
    covered = False
    for graph, leaves in read_loci():
        probabilities = quartet_profile(graph, leaves, taxa)
        if probabilities is not None:
            covered = True
            totals = [a + b for a, b in zip(totals, probabilities)]
    if not covered:
        raise ValueError(f"no gene tree covers the queried quartet {taxa}")
    return topologies(taxa)[max(range(3), key=totals.__getitem__)]


def edge_centroid(graph):
    order, parent = rooted_walk(graph, next(iter(graph)))
    below = {}
    n = len(order)
    for v in reversed(order):
        below[v] = 1 + sum(below[u] for u in graph[v] if u != parent[v])
        most = max([n - below[v]] + [below[u] for u in graph[v] if u != parent[v]])
        if most <= n // 2:
            return v
    raise AssertionError("every nonempty tree has a centroid")


def arm_representatives(graph, labels):
    """One leaf label on each oriented side of every edge."""
    order, parent = rooted_walk(graph, next(iter(graph)))
    representatives = {}
    for v in reversed(order):
        if parent[v] is not None:
            representatives[parent[v], v] = (
                labels[v] if v in labels else next(
                    representatives[v, u] for u in graph[v] if u != parent[v]))
    for v in order:
        for u in graph[v]:
            if u != parent[v]:
                representatives[u, v] = (
                    labels[v] if v in labels else next(
                        representatives[v, w] for w in graph[v] if w != u))
    return representatives


def restrict_arm(graph, at, neighbor):
    arm = {at: [neighbor], neighbor: [at]}
    route = [(neighbor, at)]
    for v, back in route:
        for u in graph[v]:
            if u != back:
                arm[v].append(u)
                arm[u] = [v]
                route.append((u, v))
    return arm


def recover_species_tree(taxa, quartet):
    """Insert taxa by edge-centroid queries to the supplied quartet oracle."""
    taxa = tuple(taxa)
    n = len(taxa)
    if n < 4 or len(set(taxa)) != n:
        raise ValueError("unrooted quartet reconstruction needs four distinct species")
    graph = {0: [n], 1: [n], 2: [n], n: [0, 1, 2]}
    labels = dict(enumerate(taxa[:3]))
    for i in range(3, n):
        representatives = arm_representatives(graph, labels)
        candidate = graph
        while len(candidate) > 2:
            separator = edge_centroid(candidate)
            arm_label = [representatives[separator, u] for u in graph[separator]]
            query = tuple(sorted([taxa[i], *arm_label]))
            first, second = quartet(query)
            mate = next(x for part in (first, second) if taxa[i] in part for x in part if x != taxa[i])
            neighbor = graph[separator][arm_label.index(mate)]
            if neighbor not in candidate[separator]:
                raise ValueError(f"incompatible quartet mode on {query}")
            candidate = restrict_arm(candidate, separator, neighbor)
        a, b = candidate
        link = n + i - 2
        graph[a].remove(b)
        graph[b].remove(a)
        graph[a].append(link)
        graph[b].append(link)
        graph[i] = [link]
        graph[link] = [a, b, i]
        labels[i] = taxa[i]
    return graph, labels


def inferred_separation(graph, labels):
    """Compute raw additive STEQ dissimilarities on a binary single-copy tree."""
    count = {}
    order, parent = rooted_walk(graph, next(iter(graph)))
    n = len(labels)
    for u in reversed(order):
        count[u] = int(u in labels) + sum(count[v] for v in graph[u] if v != parent[u])
    half = {}
    for u in order:
        if u in labels:
            continue
        arms = [(v, n - count[u] if v == parent[u] else count[v]) for v in graph[u]]
        for v, a in arms:
            b, c = (value for w, value in arms if w != v)
            half[u, v] = Fraction((b - 1) * (c - 1) + a - 1, 2)
    lengths = {pair(v, u): half.get((v, u), 0) + half.get((u, v), 0)
               for v in graph for u in graph[v]}
    output = {}
    for x in labels:
        order, parent = rooted_walk(graph, x)
        d = {x: Fraction(0)}
        for y in order[1:]:
            d[y] = d[parent[y]] + lengths[pair(y, parent[y])]
            if y in labels and labels[x] < labels[y]:
                output[labels[x], labels[y]] = d[y]
    return output
