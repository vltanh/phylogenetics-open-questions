"""Joint cut-constrained alignments and unrooted binary trees, with unit costs."""

from collections import defaultdict
from functools import cache
from itertools import combinations, product
import argparse
import json

GAP = "-"


def edit_table(left, right):
    table = [[i] + [0] * len(right) for i in range(len(left) + 1)]
    table[0] = list(range(len(right) + 1))
    for i, x in enumerate(left, 1):
        for j, y in enumerate(right, 1):
            table[i][j] = min(table[i-1][j] + 1, table[i][j-1] + 1,
                              table[i-1][j-1] + (x != y))
    return table


def cut_at(rows, anchor, midpoint):
    """Enumerate Stoye's pairwise excess objective for one DCA split."""
    lengths = tuple(map(len, rows))
    excess = {}
    for i, j in combinations(range(len(rows)), 2):
        prefix = edit_table(rows[i], rows[j])
        suffix = edit_table(rows[i][::-1], rows[j][::-1])
        excess[i, j] = [
            [prefix[a][b] + suffix[lengths[i] - a][lengths[j] - b] - prefix[-1][-1]
             for b in range(lengths[j] + 1)]
            for a in range(lengths[i] + 1)
        ]
    domains = [(midpoint,) if i == anchor else range(length + 1)
               for i, length in enumerate(lengths)]
    return min(product(*domains),
               key=lambda c: sum(table[c[i]][c[j]] for (i, j), table in excess.items()))


def dca_blocks(rows, width):
    """Return terminal blocks in alignment order, preserving every row."""
    if not isinstance(width, int) or width < 1:
        raise ValueError("block width must be positive")
    pending = [rows]
    while pending:
        block = pending.pop()
        anchor = max(range(len(block)), key=lambda i: len(block[i]))
        length = len(block[anchor])
        if length <= width:
            yield block
            continue
        cut = cut_at(block, anchor, length // 2)
        pending.append(tuple(row[c:] for row, c in zip(block, cut)))
        pending.append(tuple(row[:c] for row, c in zip(block, cut)))


def column_scoring(edges, leaf_count, alphabet):
    neighbors = defaultdict(list)
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    root = min(v for v in neighbors if v >= leaf_count)
    traversal = [(root, None)]
    children = defaultdict(list)
    for v, parent in traversal:
        children[v] = [u for u in neighbors[v] if u != parent]
        traversal.extend((u, v) for u in children[v])

    @cache
    def score(column):
        costs = {}
        for v, _ in reversed(traversal):
            if v < leaf_count:
                costs[v] = {column[v]: 0}
                continue
            costs[v] = {
                x: sum(min(cost + (x != y) for y, cost in costs[u].items())
                       for u in children[v])
                for x in alphabet
            }
        return min(costs[root].values())

    return score


def align_block(rows, column_score):
    lengths = tuple(map(len, rows))
    zero = (0,) * len(rows)
    costs = {zero: 0}
    steps = {}
    for end in product(*(range(length + 1) for length in lengths)):
        if end == zero:
            continue
        available = sum(1 << i for i, p in enumerate(end) if p)
        mask = available
        best = None
        while mask:
            active = tuple((mask >> i) & 1 for i in range(len(rows)))
            start = tuple(p - use for p, use in zip(end, active))
            column = tuple(row[p-1] if use else GAP
                           for row, p, use in zip(rows, end, active))
            candidate = costs[start] + column_score(column), start, column
            if best is None or candidate < best:
                best = candidate
            mask = (mask - 1) & available
        costs[end], previous, column = best
        steps[end] = previous, column
    traceback = []
    state = lengths
    while state != zero:
        state, column = steps[state]
        traceback.append(column)
    return costs[lengths], tuple(reversed(traceback))


def canonical(edges):
    return tuple(sorted((min(u, v), max(u, v)) for u, v in edges))


def nni_neighbors(edges, leaf_count):
    neighbors = defaultdict(list)
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    current = set(edges)
    for u, v in edges:
        if u < leaf_count or v < leaf_count:
            continue
        held = min(x for x in neighbors[u] if x != v)
        for moved in sorted(x for x in neighbors[v] if x != u):
            remaining = current.difference(canonical(((u, held), (v, moved))))
            yield canonical(remaining.union(((u, moved), (v, held))))


def packing_bound(edges, ordered_pairs):
    neighbors = defaultdict(list)
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    used = set()
    bound = 0
    for cost, u, v in ordered_pairs:
        if not cost:
            break
        frontier = [(u, None, frozenset())]
        while frontier:
            vertex, parent, path = frontier.pop()
            if vertex == v:
                break
            frontier.extend((child, vertex, path | {(min(vertex, child), max(vertex, child))})
                            for child in neighbors[vertex] if child != parent)
        if used.isdisjoint(path):
            bound += cost
            used.update(path)
    return bound


def search(rows, edges, width):
    if len(rows) < 4 or any(GAP in row for row in rows):
        raise ValueError("provide at least four ungapped input strings")
    edges = canonical(edges)
    vertices = set(range(2 * len(rows) - 2))
    degrees = {v: 0 for v in vertices}
    neighbors = defaultdict(set)
    for u, v in edges:
        if u not in vertices or v not in vertices or u == v or v in neighbors[u]:
            raise ValueError("invalid initial edge")
        degrees[u] += 1
        degrees[v] += 1
        neighbors[u].add(v)
        neighbors[v].add(u)
    if any(degree != (1 if v < len(rows) else 3) for v, degree in degrees.items()):
        raise ValueError("use leaf labels 0 through k−1 and internal labels k through 2k−3")
    reached = {0}
    frontier = [0]
    while frontier:
        fresh = neighbors[frontier.pop()] - reached
        reached.update(fresh)
        frontier.extend(fresh)
    if reached != vertices:
        raise ValueError("initial tree is disconnected")
    blocks = tuple(dca_blocks(rows, width))
    alphabet = sorted(set("".join(rows)) | {GAP})
    ordered_pairs = sorted(
        [(sum(edit_table(block[u], block[v])[-1][-1] for block in blocks), u, v)
         for u, v in combinations(range(len(rows)), 2)],
        reverse=True,
    )

    @cache
    def evaluate(tree):
        score = column_scoring(tree, len(rows), alphabet)
        solutions = [align_block(block, score) for block in blocks]
        return sum(cost for cost, _ in solutions), tuple(
            column for _, alignment in solutions for column in alignment)

    cost, alignment = evaluate(edges)
    history = [(cost, edges, alignment)]
    while True:
        choices = [
            (evaluate(candidate)[0], candidate)
            for candidate in nni_neighbors(edges, len(rows))
            if packing_bound(candidate, ordered_pairs) < cost
        ]
        next_cost, candidate = min(choices, default=(cost, edges))
        if next_cost >= cost:
            return blocks, history
        edges = candidate
        cost, alignment = evaluate(edges)
        history.append((cost, edges, alignment))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON with rows, initial edges and width")
    arguments = parser.parse_args()
    with open(arguments.input, encoding="utf-8") as source:
        config = json.load(source)
    blocks, history = search(config["rows"], config["edges"], config["width"])
    print(json.dumps({"blocks": blocks, "moves": [
        {"cost": cost, "edges": edges, "aligned_rows": [
            "".join(column[i] for column in alignment) for i in range(len(config["rows"]))]}
        for cost, edges, alignment in history]}, indent=2))


if __name__ == "__main__":
    main()
