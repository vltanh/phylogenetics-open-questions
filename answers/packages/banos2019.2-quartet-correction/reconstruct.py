"""Correct dense reduced quartet calls and reconstruct a level-1 network.

Each sorted four-taxon support uses labels 0, 1, 2 for the three split
pairings and 3, 4, 5 for the same pairings taken as cycle opposites.
A missing call is encoded by None.
"""

from collections import Counter
from dataclasses import dataclass
from functools import cache, cmp_to_key
from itertools import combinations, permutations


PAIRINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def pairings(q):
    return [frozenset((frozenset((q[i], q[j])), frozenset((q[k], q[l]))))
            for (i, j), (k, l) in PAIRINGS]


def split_label(q, first_pair):
    first_pair = frozenset(first_pair)
    return next(i for i, pairing in enumerate(pairings(q)) if first_pair in pairing)


def cycle_label(q, order):
    return 3 + split_label(q, (order[0], order[2]))


def circular_orders(items):
    first, *rest = items
    for path in permutations(rest):
        if path[0] < path[-1]:
            yield (first,) + path


def five_profiles():
    """Yield the 105 normalized 5-taxon profiles, with rows indexed by omitted leaf."""
    five = tuple(range(5))
    quartets = [tuple(x for x in five if x != omit) for omit in five]
    for middle in five:
        for cherries in pairings(quartets[middle]):
            yield tuple(split_label(q, next(pair for pair in cherries if pair <= set(q)))
                        for q in quartets)
    for pair in combinations(five, 2):
        others = tuple(x for x in five if x not in pair)
        for order in circular_orders((-1,) + others):
            labels = []
            for q in quartets:
                if set(pair) <= set(q):
                    labels.append(split_label(q, pair))
                    continue
                representative = next(x for x in q if x in pair)
                circle = tuple(representative if x == -1 else x for x in order)
                labels.append(cycle_label(q, circle))
            yield tuple(labels)
    for order in circular_orders(five):
        for hybrid in five:
            h = order.index(hybrid)
            path = order[h + 1:] + order[:h]
            yield tuple(split_label(q, path[:2]) if omit == hybrid else
                        cycle_label(q, tuple(x for x in order if x != omit))
                        for omit, q in enumerate(quartets))


@cache
def panel_tables():
    tables = [{} for _ in range(5)]
    for profile in five_profiles():
        for anchor, output in enumerate(profile):
            key = profile[:anchor] + profile[anchor + 1:]
            if tables[anchor].get(key, output) != output:
                raise AssertionError("five-leaf anchor table has an ambiguous prediction")
            tables[anchor][key] = output
    return tables


def four_sets(five):
    return [five[:i] + five[i + 1:] for i in range(5)]


def repair(taxa, observed, errors, erasures):
    """Repair valid dense calls under 2*errors + erasures < n-3."""
    size = len(taxa)
    if type(errors) is not int or type(erasures) is not int:
        raise ValueError("Budgets must be integers")
    if not (0 <= errors and 0 <= erasures and 2 * errors + erasures < size - 3):
        raise ValueError("Budgets must satisfy 2*errors + erasures < n-3")
    tables = panel_tables()
    budget = 2 * errors + erasures
    answer = {}
    for q in combinations(taxa, 4):
        direct = observed.get(q)
        votes = Counter(() if direct is None else (direct,))
        anchors_used = 0
        for anchor in taxa:
            if anchors_used == budget:
                break
            if anchor in q:
                continue
            five = tuple(sorted(q + (anchor,)))
            omitted = five.index(anchor)
            inputs = tuple(observed.get(support) for i, support in enumerate(four_sets(five)) if i != omitted)
            predicted = tables[omitted].get(inputs)
            if predicted is not None:
                votes[predicted] += 1
            anchors_used += 1
        winner, count = votes.most_common(1)[0] if votes else (None, 0)
        if winner is None or count <= errors:
            raise ValueError(f"No clear winning call for {q} under the supplied budget")
        if sum(votes.values()) - count > errors:
            raise ValueError(f"Conflicting predictions for {q} under the supplied budget")
        answer[q] = winner
    return answer


def adjacent(edges):
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    return adj


def blob_tree(taxa, clean):
    """Recover the exact global tree of blobs from its normalized quartet table."""
    anchor, *other = taxa
    stars = {q for q in combinations(taxa, 4) if anchor in q and clean[q] >= 3}
    for remaining in combinations(other, 4):
        five = (anchor,) + remaining
        panels = four_sets(five)
        if sum(clean[q] >= 3 for q in panels) == 4:
            stars.update(panels[1:])

    clusters = {frozenset((a,)) for a in other}
    for a, b in combinations(other, 2):
        members = {a, b}
        for x in other:
            if x == a or x == b:
                continue
            q = tuple(sorted((anchor, a, b, x)))
            if q in stars or clean[q] != split_label(q, (a, b)):
                members.add(x)
        clusters.add(frozenset(members))

    names = {}
    next_vertex = min(taxa) - 1
    for clade in sorted(clusters, key=lambda c: (len(c), sorted(c))):
        if len(clade) == 1:
            names[clade] = next(iter(clade))
        else:
            names[clade] = next_vertex
            next_vertex -= 1
    whole = frozenset(other)
    edges = [(anchor, names[whole])]
    for cluster in clusters - {whole}:
        supersets = (c for c in clusters if cluster < c)
        parent = min(supersets, key=len)
        edges.append((names[cluster], names[parent]))
    return edges


def reps_at(tree, center):
    representatives = {}
    for port in tree[center]:
        queue = [(center, port)]
        leaves = []
        for parent, v in queue:
            if len(tree[v]) == 1:
                leaves.append(v)
            else:
                queue.extend((v, w) for w in tree[v] if w != parent)
        representatives[min(leaves)] = port
    return representatives


def circle_from_anchor(leaves, anchor, clean):
    """Use a fixed anchor and the opposite pairing to recover a circular order."""
    others = tuple(x for x in leaves if x != anchor)

    def middle(a, b, c):
        q = tuple(sorted((anchor, a, b, c)))
        label = clean[q]
        if label < 3:
            raise ValueError("Expected a cycle quartet containing the cycle anchor")
        opposites = pairings(q)[label - 3]
        return next(x for pair in opposites if anchor in pair for x in pair if x != anchor)

    ends = set(others) - {middle(a, b, c) for a, b, c in combinations(others, 3)}
    first = min(ends)

    def compare(a, b):
        if a == b:
            return 0
        return -1 if middle(first, a, b) == a else 1

    return (anchor, first) + tuple(sorted(set(others) - {first}, key=cmp_to_key(compare)))


@dataclass
class Reconstructed:
    leaves: tuple
    edges: list
    hybrid_arcs: list


def assemble(taxa, clean):
    """Construct the reduced topology. Four-cycles have no marked hybrid vertex."""
    skeleton_edges = blob_tree(taxa, clean)
    skeleton = adjacent(skeleton_edges)
    edges, hybrid_arcs = [], []
    endpoint = {}
    next_vertex = min(skeleton) - 1
    for v in sorted(skeleton):
        if len(skeleton[v]) < 4:
            endpoint.update({(v, w): v for w in skeleton[v]})
            continue
        representatives = reps_at(skeleton, v)
        leaves = tuple(sorted(representatives))
        hybrid = None
        if len(leaves) > 4:
            candidates = set(leaves)
            for q in combinations(leaves, 4):
                if clean[q] >= 3:
                    candidates.intersection_update(q)
            if len(candidates) != 1:
                raise ValueError("No unique hybrid representative on the cycle")
            hybrid = candidates.pop()
        order = circle_from_anchor(leaves, leaves[0] if hybrid is None else hybrid, clean)
        nodes = []
        for representative in order:
            endpoint[v, representatives[representative]] = next_vertex
            nodes.append(next_vertex)
            next_vertex -= 1
        edges.extend(zip(nodes, nodes[1:] + nodes[:1], strict=True))
        if hybrid is not None:
            hybrid_arcs.extend(((nodes[1], nodes[0]), (nodes[-1], nodes[0])))
    edges.extend((endpoint[u, v], endpoint[v, u]) for u, v in skeleton_edges)
    return Reconstructed(tuple(taxa), edges, hybrid_arcs)


def reconstruct(taxa, observed, errors=0, erasures=0):
    taxa = tuple(sorted(taxa))
    if len(taxa) < 4 or len(set(taxa)) != len(taxa) or any(type(x) is not int for x in taxa):
        raise ValueError("Expected at least four distinct integer taxon labels")
    taxon_set = set(taxa)
    for support, value in observed.items():
        if len(support) != 4 or tuple(sorted(set(support))) != support or not set(support) <= taxon_set:
            raise ValueError("Every support must consist of four distinct listed taxa in sorted order")
        if value is not None and (type(value) is not int or not 0 <= value <= 5):
            raise ValueError("Every supplied label must be an integer from 0 to 5 or null")
    clean = repair(taxa, observed, errors, erasures)
    return assemble(taxa, clean)


if __name__ == "__main__":
    from dataclasses import asdict
    from json import dump, load
    import sys

    instance = load(sys.stdin)
    calls = {}
    for row in instance["quartets"]:
        key = tuple(row["taxa"])
        if key in calls:
            raise ValueError(f"Duplicate quartet row for {key}")
        calls[key] = row["label"]
    result = reconstruct(instance["taxa"], calls, instance.get("errors", 0), instance.get("erasures", 0))
    dump(asdict(result), sys.stdout, indent=2)
    print()
