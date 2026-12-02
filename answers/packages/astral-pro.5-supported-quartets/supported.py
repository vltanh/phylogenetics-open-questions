"""Reference scorer for a tagged binary refinement of a multicopy gene tree."""

from collections import Counter
from itertools import combinations, product
import json
import sys


def pair_key(a, b):
    return (a, b) if a <= b else (b, a)


def split_key(a, b, c, d):
    return tuple(sorted((pair_key(a, b), pair_key(c, d))))


def distance_table(edges, copies):
    """Find all unit path lengths between copies in the original tree."""
    neighbors = {}
    for a, b in edges:
        neighbors.setdefault(a, []).append(b)
        neighbors.setdefault(b, []).append(a)

    distances = {}
    for source in copies:
        pending = [(source, None, 0)]
        while pending:
            node, parent, distance = pending.pop()
            if node in copies:
                distances[pair_key(source, node)] = distance
            pending.extend((child, node, distance + 1)
                           for child in neighbors[node] if child != parent)
    return distances


def displayed_pairing(distances, quartet):
    """Return the original displayed copy pairing, or None for a star."""
    a, b, c, d = quartet
    pairings = ((a, b, c, d), (a, c, b, d), (a, d, b, c))
    sums = [distances[pair_key(x, y)] + distances[pair_key(z, w)]
            for x, y, z, w in pairings]
    minimum = min(sums)
    return pairings[sums.index(minimum)] if sums.count(minimum) == 1 else None


def lca_table(root, children):
    """Record each pair once at its lowest common ancestor."""
    ancestor = {}
    depth = {}
    traversal = [(root, 0)]
    order = []
    while traversal:
        node, level = traversal.pop()
        depth[node] = level
        order.append(node)
        traversal.extend((child, level + 1) for child in children.get(node, ()))

    descendants = {}
    for node in reversed(order):
        if node in children:
            left, right = children[node]
            left_descendants, right_descendants = descendants[left], descendants[right]
            for a, b in product(left_descendants, right_descendants):
                ancestor[pair_key(a, b)] = node
            below = left_descendants + right_descendants
            for other in below:
                ancestor[pair_key(node, other)] = node
        else:
            below = []
        ancestor[node, node] = node
        descendants[node] = [node, *below]
    return ancestor, depth


def weighted_quartets(edges, root, children, species, speciations):
    """Map original supported species quartets to numbers of per-locus classes.

    The input scaffold must refine the unrooted original tree on its copy IDs.
    Its rooting and speciation/duplication tags are supplied by the caller.
    """
    copies = sorted(species)
    if len(copies) < 4:
        return Counter()
    distances = distance_table(edges, species)
    ancestor, depth = lca_table(root, children)
    speciations = set(speciations)
    classes = {}
    for quartet in combinations(copies, 4):
        taxa = tuple(sorted(species[copy] for copy in quartet))
        if len(set(taxa)) < 4:
            continue
        pairing = displayed_pairing(distances, quartet)
        if pairing is None:
            continue
        if any(ancestor[pair_key(ancestor[pair_key(a, b)], c)] not in speciations
               for a, b, c in combinations(quartet, 3)):
            continue

        a, b, c, d = pairing
        cross_ancestors = (ancestor[pair_key(x, y)] for x, y in product((a, b), (c, d)))
        anchor = max(cross_ancestors, key=depth.__getitem__)
        split = split_key(*(species[copy] for copy in pairing))
        previous = classes.setdefault((taxa, anchor), split)
        if previous != split:
            raise ValueError("Inconsistent quartet class. Check the refinement and tags.")
    return Counter(classes.values())


def main():
    data = json.load(sys.stdin)
    weights = weighted_quartets(**data)
    json.dump(
        [{"pairs": split, "weight": count} for split, count in sorted(weights.items())],
        sys.stdout,
    )
    print()


if __name__ == "__main__":
    main()
