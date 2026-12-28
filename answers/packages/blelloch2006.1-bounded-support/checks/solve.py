"""Exact bounded-support near-perfect phylogeny for small parameters.

Use solve(rows, q, b) or run this file on a JSON object with rows, q, b and
optional eligible [[column,state],...] pairs. Returned data certify a
tree cost within budget. Columns and taxa are numbered from zero.
"""

import json
from itertools import combinations, product
from pathlib import Path
import sys


def states_on_column(rows, column):
    groups = {}
    for taxon, row in enumerate(rows):
        state = row[column]
        groups[state] = groups.get(state, 0) | (1 << taxon)
    return groups


def pairwise_compatible(a, b, full):
    return not all((a & b, a & (full ^ b), (full ^ a) & b, (full ^ a) & (full ^ b)))


def satisfying_assignment(nvars, clauses):
    """Obtain a 2-SAT assignment by iterative Kosaraju passes."""
    graph = [[] for _ in range(2 * nvars)]
    reverse = [[] for _ in graph]
    for first, second in clauses:
        for source, target in ((first ^ 1, second), (second ^ 1, first)):
            graph[source].append(target)
            reverse[target].append(source)
    finished = []
    seen = set()
    for seed in range(len(graph)):
        if seed in seen:
            continue
        seen.add(seed)
        pending = [(seed, iter(graph[seed]))]
        while pending:
            source, neighbours = pending[-1]
            target = next(neighbours, None)
            if target is None:
                pending.pop()
                finished.append(source)
            elif target not in seen:
                seen.add(target)
                pending.append((target, iter(graph[target])))
    component = [-1] * len(graph)
    for seed in reversed(finished):
        if component[seed] >= 0:
            continue
        component[seed] = seed
        pending = [seed]
        while pending:
            for target in reverse[pending.pop()]:
                if component[target] < 0:
                    component[target] = seed
                    pending.append(target)
    rank = {seed: position for position, seed in enumerate(reversed(finished))}
    if any(component[v] == component[v + 1] for v in range(0, len(graph), 2)):
        return None
    return [rank[component[v]] > rank[component[v + 1]] for v in range(0, len(graph), 2)]


def compatible_split_selection(columns, full):
    """Dress–Steel split criterion, encoded by the Gusfield–Wu 2-SAT reduction."""
    candidates, clauses = [], []
    for _, blocks in columns:
        if len(blocks) <= 1:
            continue
        offset = 2 * len(candidates)
        if len(blocks) == 2:
            candidates.append(blocks[0])
            clauses.append((offset, offset))
        else:
            assert len(blocks) == 3
            candidates.extend(blocks)
            clauses.extend(combinations((offset, offset + 2, offset + 4), 2))
    for (i, a), (j, b) in combinations(enumerate(candidates), 2):
        if not pairwise_compatible(a, b, full):
            clauses.append((2 * i + 1, 2 * j + 1))
    model = satisfying_assignment(len(candidates), clauses)
    if model is None:
        return None
    return tuple(split for split, keep in zip(candidates, model) if keep)


def state_trees(blocks):
    """Enumerate state-tree edge-split families via Prüfer words."""
    size = len(blocks)
    full = sum(blocks)
    for word in product(range(size), repeat=size - 2):
        degree = [1] * size
        for vertex in word:
            degree[vertex] += 1
        adj = [[] for _ in blocks]
        for vertex in word:
            leaf = degree.index(1)
            adj[vertex].append(leaf)
            adj[leaf].append(vertex)
            degree[vertex] -= 1
            degree[leaf] = 0
        a, b = (j for j, count in enumerate(degree) if count == 1)
        adj[a].append(b)
        adj[b].append(a)

        def collect(vertex, parent):
            mask = blocks[vertex]
            for child in adj[vertex]:
                if child != parent:
                    mask |= collect(child, vertex)
            if parent is not None:
                splits.append((mask, full ^ mask))
            return mask

        splits = []
        collect(0, None)
        yield splits


def test_refinement(columns, full):
    """Return a split selection on success or original obstruction columns."""
    small, large = [], []
    for index, column in enumerate(columns):
        blocks = tuple(mask for _, mask in column)
        if len(blocks) <= 3:
            small.append((index, blocks))
        else:
            large.append((index, blocks))
    tree_options = (state_trees(blocks) for _, blocks in large)
    witness = set()
    for choice in product(*tree_options):
        variant = small + [(index, split) for (index, _), family in zip(large, choice)
                           for split in family]
        selection = compatible_split_selection(variant, full)
        if selection is not None:
            return selection, set()
        kept = variant[:]
        index = 0
        while index < len(kept):
            without = kept[:index] + kept[index + 1:]
            if compatible_split_selection(without, full) is None:
                kept = without
            else:
                index += 1
        assert len(kept) <= 3
        witness.update(original_index for original_index, _ in kept)
    return None, witness


def bipartitions(mask):
    # Keep the least-numbered taxon in one fixed side to avoid duplicates.
    fixed = mask & -mask
    rest = mask ^ fixed
    side = rest
    while side:
        yield mask ^ side, side
        side = (side - 1) & rest


def identify_repeated_labels(labels, edges, taxa):
    """Use the first edge on each duplicate-label path to break the quotient cycle."""
    active = dict(enumerate(map(tuple, labels)))
    while True:
        representatives = {}
        duplicate = None
        for node, label in active.items():
            if label in representatives:
                duplicate = representatives[label], node
                break
            representatives[label] = node
        if duplicate is None:
            break
        keep, remove = duplicate
        adjacent = {node: [] for node in active}
        for a, b in edges:
            adjacent[a].append(b)
            adjacent[b].append(a)
        parents = {keep: None}
        pending = [keep]
        while remove not in parents:
            node = pending.pop()
            for neighbour in adjacent[node]:
                if neighbour not in parents:
                    parents[neighbour] = node
                    pending.append(neighbour)
        first = remove
        while parents[first] != keep:
            first = parents[first]
        edges = [(keep if a == remove else a, keep if b == remove else b)
                 for a, b in edges if {a, b} != {keep, first}]
        taxa = [keep if node == remove else node for node in taxa]
        del active[remove]
    renumber = {node: index for index, node in enumerate(active)}
    return (list(active.values()), [(renumber[a], renumber[b]) for a, b in edges],
            [renumber[node] for node in taxa])


def make_tree(selection, full, columns):
    """Assemble the split hierarchy, label refined states, then coarsen them."""
    count = full.bit_count()
    clusters = set()
    for side in selection:
        clusters.add(full ^ side if side & 1 else side)
    clusters.update(1 << taxon for taxon in range(count))
    clusters.add(full)
    ordered = sorted(clusters, key=lambda mask: (mask.bit_count(), mask))
    parent = [next((j for j in range(i + 1, len(ordered))
                    if mask & ordered[j] == mask), None)
              for i, mask in enumerate(ordered)]
    children = [[] for _ in ordered]
    for i, target in enumerate(parent):
        if target is not None:
            children[target].append(i)
    labels = [[] for _ in ordered]
    inf = 2 * len(ordered)
    for blocks in columns:
        states = tuple(range(len(blocks)))
        dp = []
        for mask, kids in zip(ordered, children):
            if mask.bit_count() == 1:
                observed = next(state for state, (_, block) in enumerate(blocks) if mask & block)
                dp.append([0 if state == observed else inf for state in states])
            else:
                dp.append([sum(min(cost + (s != t) for t, cost in enumerate(dp[kid]))
                               for kid in kids) for s in range(len(states))])
        chosen = [0] * len(ordered)
        for i in reversed(range(len(ordered))):
            target = parent[i]
            chosen[i] = min(range(len(states)), key=lambda s:
                            dp[i][s] + (target is not None and s != chosen[target]))
            labels[i].append(blocks[chosen[i]][0])
    edges = [(i, p) for i, p in enumerate(parent) if p is not None]
    taxa = [ordered.index(1 << i) for i in range(count)]
    labels, edges, taxa = identify_repeated_labels(labels, edges, taxa)
    mutations = sum(a != b for i, j in edges for a, b in zip(labels[i], labels[j]))
    return {"edges": edges, "taxa": taxa, "labels": labels, "mutations": mutations}


def solve(rows, q, b, eligible=None):
    if not rows or any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("Supply a nonempty rectangular list of rows")
    if q < 0 or b < 0:
        raise ValueError("q and b must be nonnegative")
    initial = tuple(tuple(states_on_column(rows, c).items()) for c in range(len(rows[0])))
    small = {(c, state) for c, groups in enumerate(initial)
             for state, mask in groups if mask.bit_count() <= b}
    eligible = small if eligible is None else {tuple(pair) for pair in eligible}
    if not eligible <= small:
        raise ValueError("Each eligible state must occur in one to b taxa")
    full = (1 << len(rows)) - 1

    def search(columns, budget):
        selection, witness = test_refinement(columns, full)
        if selection is not None:
            return selection, columns
        if budget == 0:
            return None
        for index in sorted(witness):
            blocks = columns[index]
            for j, (state, mask) in enumerate(blocks):
                if (index, state) not in eligible:
                    continue
                for a, d in bipartitions(mask):
                    split = blocks[:j] + ((state, a), (state, d)) + blocks[j + 1:]
                    result = search(columns[:index] + (split,) + columns[index + 1:], budget - 1)
                    if result is not None:
                        return result
        return None

    result = search(initial, q)
    if result is None:
        return None
    selection, refined = result
    tree = make_tree(selection, full, refined)
    tree["baseline"] = sum(len(column) - 1 for column in initial)
    return tree


if __name__ == "__main__":
    entry = json.loads(Path(sys.argv[1]).read_text())
    limit = entry.pop("q")
    for budget in range(limit + 1):
        answer = solve(q=budget, **entry)
        if answer is not None:
            break
    else:
        answer = None
    print(json.dumps(answer, indent=2))
