"""Recover genetic quartets and both orientations of each contact from a set."""

from collections import Counter
from itertools import permutations, product

from obstruction import PORTS, TAXA, cycle_deletions
from verify import edge, quartet, tree_quartets


def select(taxa, support):
    """Apply the panel tests to unordered quartet trees on distinct labels."""
    rules = Counter(frozenset(a + b) for a, b in support)
    ambiguous = {leaves for leaves, count in rules.items() if count > 1}
    selected = {(a, b) for a, b in support if frozenset(a + b) not in ambiguous}
    contacts = set()

    def clash(a, b, c, d):
        return frozenset((a, b, c, d)) in ambiguous

    def block(x, i, j, k):
        return frozenset(z for z in taxa if not (
            clash(x, i, j, z) or clash(x, i, k, z) or clash(x, j, k, z)))

    for x, y, i, j, k, l in permutations(taxa, 6):
        if not (clash(x, y, i, j) and clash(x, i, j, k) and clash(y, i, j, k)
                and clash(x, i, j, l) and clash(y, i, j, l) and clash(x, i, k, l)
                and not clash(i, j, k, l)):
            continue
        contacts.add((block(x, i, j, k), block(y, i, j, k)))
        paired = quartet((x, i, y, j))
        if paired in support:
            selected.add(paired)
            single = quartet((x, i, j, k))
            if single in support and quartet((x, i, y, k)) in support:
                selected.add(single)
    return selected, contacts


def check(taxa, histories, blocks):
    genetic = tree_quartets(histories[0], taxa)
    support = set().union(*(tree_quartets(t, taxa) for t in histories))
    contacts = {(frozenset(a), frozenset(b)) for a, b in blocks}
    assert select(taxa, support) == (genetic, contacts | {(b, a) for a, b in contacts})


def bridge(left, right):
    """Join disjoint six-cycles at chosen ports and use their actual edge deletions."""
    taxa = set(range(10))
    graph = {edge(10 + left, 16 + right)}
    blocks = []
    choices = []
    for side, join in enumerate((left, right)):
        vertices = [10 + 6 * side + i for i in range(6)]
        ring = [edge(v, vertices[i - 1]) for i, v in enumerate(vertices)]
        graph.update(ring)
        choices.append([ring[0], ring[1], ring[-1]])
        local = set(range(5 * side, 5 * side + 5))
        labels = iter(sorted(local))
        ports = []
        for i, v in enumerate(vertices):
            if i == join:
                ports.append(taxa - local)
            else:
                t = next(labels)
                graph.add(edge(v, t))
                ports.append({t})
        blocks.append((ports[0], ports[-1]))
    # Leaving degree-two vertices in a deletion preserves its quartet set.
    histories = [graph - {a, b} for a, b in product(*choices)]
    check(taxa, histories, blocks)


def verify():
    trees = cycle_deletions()
    check(TAXA, [trees[0]], [])
    check(TAXA, [trees[i] for i in (0, 1, -1)], [(PORTS[0], PORTS[-1])])
    for i, j in ((0, 5), (0, 2), (1, 3)):
        bridge(i, j)
    print("Exact recovery on the tree, the QFM obstruction and joined cycles.")


if __name__ == "__main__":
    verify()
