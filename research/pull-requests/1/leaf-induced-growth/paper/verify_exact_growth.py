"""Exact finite certificate for the growth constant of leaf-induced tree shapes.

Run with Python 3.10 or later. Every comparison in the certificate uses integers.
"""

from itertools import combinations_with_replacement
from typing import NamedTuple


LIMIT = 9
DEN = 2080
K_NUM, K_DEN = 49, 32


class Row(NamedTuple):
    # The mathematical vector is entries / (DEN * 65**(exponent/10)).
    entries: tuple
    exponent: int


def small_trees():
    """Index the leaf by 0. Enumerate unordered joins by increasing leaf count."""
    by_size = [[], [0]]
    children = [None]
    sizes = [1]
    decks = [frozenset({0})]
    index = {}
    for n in range(2, LIMIT + 1):
        by_size.append([])
        for a in range(1, n // 2 + 1):
            for left in by_size[a]:
                for right in by_size[n - a]:
                    if a == n - a and right < left:
                        continue
                    t = len(children)
                    index[left, right] = t
                    children.append((left, right))
                    sizes.append(n)
                    by_size[n].append(t)
                    joined = {
                        index[min(u, v), max(u, v)]
                        for u in decks[left] for v in decks[right]
                    }
                    decks.append(decks[left] | decks[right] | joined)
    return children, sizes, decks, index


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    children, sizes, decks, index = small_trees()
    leaf = 0
    cherry = index[leaf, leaf]
    triple = index[leaf, cherry]
    comb_four = index[leaf, triple]
    balanced_four = index[cherry, cherry]
    f = index[leaf, balanced_four]
    j = index[cherry, triple]
    six = index[leaf, j]
    tracked = sorted(decks[six])
    slot = {tree: i for i, tree in enumerate(tracked)}
    other = len(tracked)
    require(len(decks) == 94 and other == 9, "Small shape counts")

    # A mask specifies the tracked shapes in a side tree's deck.
    operations = []
    for t, deck in enumerate(decks):
        mask = tuple(tree in deck for tree in tracked)
        operations.append((sizes[t], mask, len(deck) - sum(mask)))

    def extend(row, t):
        n, mask, extra = operations[t]
        old = row.entries
        gain = sum(v for v, active in zip(old, mask) if active) + extra * old[-1]
        new = tuple(gain if active else gain + v for v, active in zip(old, mask))
        return Row(new + (gain + old[-1],), row.exponent + n)

    # First row is identically one. Second row gives special weights to the leaf
    # and cherry, a common weight to the other seven tracked trees, and a
    # default weight to every untracked tree.
    special = tuple({0: 1176, cherry: 2352}.get(t, 3136) for t in tracked)
    rows = [Row((DEN,) * (other + 1), 0), Row(special + (3185,), 0)]
    instructions = [
        (1, six), (2, leaf), (3, cherry), (0, cherry),
        (1, triple), (1, comb_four), (1, balanced_four), (1, f), (1, j),
        (1, index[leaf, f]), (1, index[cherry, comb_four]),
        (1, index[cherry, balanced_four]), (2, cherry), (3, triple),
        (5, leaf), (6, leaf), (9, leaf), (10, leaf), (14, leaf), (15, leaf),
        (17, cherry), (21, cherry),
    ]
    for parent, side in instructions:
        rows.append(extend(rows[parent], side))

    def strictly_dominated(left, right):
        left_factor = 65**right.exponent
        right_factor = 65**left.exponent
        return all(x**10 * left_factor < y**10 * right_factor
                   for x, y in zip(left.entries, right.entries))

    # These transitions are identities as functions of the leaf marker.
    # The row definitions give the first 22. The last closes the critical cycle.
    identities = {edge: target for target, edge in enumerate(instructions, start=2)}
    identities[4, leaf] = 1
    transitions = 0
    for i, row in enumerate(rows):
        values, e = row
        require(max(values) == values[-1], f"Default weight in row {i}")
        cap_left = (K_DEN * values[-1])**10
        cap_right = (K_NUM * DEN)**10 * 65**e
        require(cap_left == cap_right if i == 1 else cap_left < cap_right,
                f"Strict weight cap or normalized critical row {i}")
        for t in tracked:
            require(all(values[slot[u]] <= values[slot[t]] for u in decks[t]),
                    f"Containment monotonicity in row {i}")
        for t in range(len(decks)):
            successor = extend(row, t)
            if (i, t) in identities:
                target = rows[identities[i, t]]
                require(all(x**10 * 65**target.exponent == y**10 * 65**successor.exponent
                            for x, y in zip(successor.entries, target.entries)),
                        f"Row identity from row {i} using tree {t}")
            else:
                require(any(strictly_dominated(successor, target) for target in rows),
                        f"Missing strict transition from row {i} using tree {t}")
            transitions += 1

    cases = 0
    for x, y in combinations_with_replacement(range(len(decks)), 2):
        n = sizes[x] + sizes[y]
        if n <= LIMIT:
            continue
        # A restricted root either lies in one side or joins a nonempty shape
        # from each side. Each distinct pair is one non-leaf shape.
        pairs = {children[s] for s in decks[x] | decks[y] if s != 0}
        pairs.update((min(u, v), max(u, v)) for u in decks[x] for v in decks[y])
        multiplicities = {}
        for u, v in pairs:
            a, b = sorted((slot.get(u, other), slot.get(v, other)))
            multiplicities[a, b] = multiplicities.get((a, b), 0) + 1
        for i, (values, e) in enumerate(rows):
            score = 2 * values[-1]  # Empty shape and one-leaf shape.
            score += sum(count * min(values[a], values[b])
                         for (a, b), count in multiplicities.items())
            require((K_NUM * score)**10 < (K_DEN * DEN)**10 * 65**(e + n),
                    f"Strict base inequality for {x}, {y}, row {i}")
        cases += 1

    print(f"{len(rows)} weight vectors, {len(decks)} small trees, "
          f"{transitions - len(identities)} strict transitions and {len(identities)} identities.")
    print(f"{cases} base trees, {cases * len(rows)} strict base inequalities.")
    print("All comparisons passed in exact integer arithmetic.")


if __name__ == "__main__":
    main()
