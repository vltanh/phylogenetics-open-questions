"""Exact checks of the saturated binary gadget and the polynomial reduction."""

from collections import defaultdict
from itertools import combinations, permutations
from random import Random


def scaffold(budget):
    p = 2*budget*(budget-1)+5

    def code(i, j):
        return ((1 << i)-1) << p | ((1 << j)-1)

    parents = {code(0, 0): None}

    def attach(parent, child):
        assert parent in parents and child not in parents
        assert (parent ^ child).bit_count() == 1
        parents[child] = parent

    for i in range(1, p+1):
        attach(code(i-1, 0), code(i, 0))
    for i in (0, p):
        for j in range(1, p+1):
            attach(code(i, j-1), code(i, j))
    for i in range(p-1, 0, -1):
        attach(code(i+1, p), code(i, p))

    for bit in range(p):
        for j in range(2, budget+1):
            attach(code(0, j), code(0, j) ^ (1 << (p+bit)))
        for j in range(2, budget+(bit == 0)):
            attach(code(p, j), code(p, j) ^ (1 << (p+bit)))
    for bit in range(p):
        for i in range(2, budget):
            attach(code(i, 0), code(i, 0) ^ (1 << bit))
        for i in range(2, budget+1):
            attach(code(i, p), code(i, p) ^ (1 << bit))

    markers = [code(2*budget*i, 0) for i in range(budget)]
    return 2*p, parents, markers


def binary_component_counts(width, parents):
    counts = [[1, 0] for _ in range(width)]
    for child, parent in list(parents.items())[1:]:
        bit = (child ^ parent).bit_length()-1
        counts[bit][(child >> bit) & 1] += 1
    return counts


def component_counts(parents, values):
    counts = defaultdict(int)
    for v, parent in parents.items():
        if parent is None or values[v] != values[parent]:
            counts[values[v]] += 1
    return counts


def path(parents, a, b):
    def ancestors(v):
        out = [v]
        while parents[v] is not None:
            v = parents[v]
            out.append(v)
        return out

    up, down = ancestors(a), ancestors(b)
    shared = next(v for v in up if v in down)
    return up[:up.index(shared)+1] + down[:down.index(shared)][::-1]


def check_scaffolds():
    marker_paths = 0
    for budget in range(2, 14):
        width, parents, markers = scaffold(budget)
        assert len(parents) == width*(2*budget-1)+1
        assert all(count == [budget, budget] for count in binary_component_counts(width, parents))
        for a, b in combinations(markers, 2):
            assert (a ^ b).bit_count() >= 2*budget
            blocked = set(path(parents, a, b))
            values = {p: 0 if p in blocked else 2 for p in parents}
            # Put each state-two input label in its own binary fiber,
            # even if the hypothetical zero path avoids it inside the fiber.
            enlarged = dict(parents)
            dummy = max(parents)+1
            for code in sorted(blocked - set(markers)):
                enlarged[dummy] = code
                values[dummy] = 2
                dummy += 1
            assert component_counts(enlarged, values)[2] > budget
            marker_paths += 1
    return marker_paths


def lift(source_rows, source_parents):
    """Return target rows and the candidate tree obtained by lifting the source tree."""
    count = len(source_rows)
    budget = count+2
    width, code_tree, markers = scaffold(budget)
    pairs = [(j, a, b) for j, column in enumerate(zip(*source_rows))
             for a, b in combinations(sorted(set(column)), 2)]
    assert pairs

    def code_source(row):
        return tuple(0 if row[j] == a else 1 if row[j] == b else 2
                     for j, a, b in pairs)

    padding = (0,)*len(pairs), (1,)*len(pairs)
    dummy = (2,)*len(pairs)
    labels = {code: (code, dummy) for code in code_tree}
    parents = dict(code_tree)
    target = {(code, dummy) for code in code_tree if code not in markers}
    next_vertex = max(code_tree)+1
    for marker in markers[1:]:
        for z in padding:
            labels[next_vertex] = marker, z
            parents[next_vertex] = marker
            target.add((marker, z))
            next_vertex += 1

    root_label = next_vertex
    for i, row in enumerate(source_rows):
        labels[next_vertex] = markers[0], code_source(row)
        p = source_parents[i]
        parents[next_vertex] = markers[0] if p is None else root_label+p
        target.add(labels[next_vertex])
        next_vertex += 1
    assert set(labels.values()) >= target
    assert len(target) == width*(2*budget-1)+1-budget+2*(budget-1)+count
    return budget, width, parents, labels


def max_target_components(width, parents, labels):
    root = next(v for v, p in parents.items() if p is None)
    counts = []
    for j in range(width):
        values = {v: (code >> j) & 1 for v, (code, _) in labels.items()}
        counts.append(component_counts(parents, values))
    for j in range(len(labels[root][1])):
        values = {v: row[j] for v, (_, row) in labels.items()}
        counts.append(component_counts(parents, values))
    return max(max(c.values()) for c in counts)


def check_lifts():
    rng = Random(521)
    checked = 0
    for count in range(2, 8):
        for _ in range(3):
            # Generate consecutive state intervals with no recurrences.
            source_rows = [(i, (i+1)//2, int(i >= count//2)) for i in range(count)]
            random_column = [0]
            for _ in range(count-1):
                random_column.append(random_column[-1] + rng.randrange(2))
            source_rows = [(*row, r) for row, r in zip(source_rows, random_column)]
            chain = [None, *range(count-1)]
            assert max(max(component_counts(dict(enumerate(chain)),
                                           dict(enumerate(col))).values())
                       for col in zip(*source_rows)) == 1
            budget, width, parents, labels = lift(source_rows, chain)
            assert max_target_components(width, parents, labels) == budget
            checked += 1

    # These two binary characters have incompatible perfect splits.
    bad_rows = [(0, 0), (0, 1), (1, 0), (1, 1)]
    for order in permutations(bad_rows):
        budget, width, parents, labels = lift(order, [None, 0, 1, 2])
        assert max_target_components(width, parents, labels) > budget
    return checked


def main():
    marker_paths = check_scaffolds()
    lifts = check_lifts()
    print(f"Verified {marker_paths} distant marker paths, {lifts} forward "
          "lifts, and 24 incompatible source-path lifts.")


if __name__ == "__main__":
    main()
