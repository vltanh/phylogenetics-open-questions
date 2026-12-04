"""Block decomposition and exact dense-completion driver for rooted triplets.

A requirement is (three_taxon_tuple, outgroup); a cell is sorted. A dense
backend returns a witness, or None if infeasible. The returned expression
records leaf substitutions and disjoint root joins without copying graphs.
"""
from dataclasses import dataclass
from itertools import combinations, product


def graph_blocks(taxa, requirements):
    """Return vertex sets of biconnected blocks, including singletons."""
    adj = {x: set() for x in taxa}
    for cell, outside in requirements:
        if len(set(cell)) != 3 or tuple(sorted(cell)) != cell or outside not in cell:
            raise ValueError("expected a sorted three-taxon cell and its outgroup")
        for x, y in combinations(cell, 2):
            adj[x].add(y)
            adj[y].add(x)
    seen, low, edges, blocks = {}, {}, [], []

    for root in sorted(adj):
        if root in seen:
            continue
        seen[root] = low[root] = len(seen)
        if not adj[root]:
            blocks.append(frozenset([root]))
            continue

        stack = [(root, None, iter(sorted(adj[root])))]
        while stack:
            u, parent, neighbors = stack[-1]
            try:
                v = next(neighbors)
            except StopIteration:
                stack.pop()
                if parent is None:
                    continue
                low[parent] = min(low[parent], low[u])
                if low[u] >= seen[parent]:
                    block = set()
                    while True:
                        edge = edges.pop()
                        block.update(edge)
                        if edge == (parent, u):
                            break
                    blocks.append(frozenset(block))
                continue

            if v not in seen:
                edges.append((u, v))
                seen[v] = low[v] = len(seen)
                stack.append((v, u, iter(sorted(adj[v]))))
            elif v != parent and seen[v] < seen[u]:
                edges.append((u, v))
                low[u] = min(low[u], seen[v])
    return blocks


def fillings(block, requirements):
    covered = {c for c, _ in requirements}
    holes = [c for c in combinations(sorted(block), 3) if c not in covered]
    for values in product(*holes):
        yield requirements | set(zip(holes, values))


@dataclass(frozen=True)
class Witness:
    operation: str
    args: tuple


def construct(taxa, requirements, dense):
    taxa, requirements = set(taxa), set(requirements)
    if not taxa:
        raise ValueError("expected a nonempty taxon set")
    blocks = graph_blocks(taxa, requirements)
    at = {x: [] for x in taxa}
    witnesses = []
    for i, block in enumerate(blocks):
        for x in block:
            at[x].append(i)
        rows = {r for r in requirements if set(r[0]) <= block}
        if len(block) == 1:
            witnesses.append(Witness("leaf", (next(iter(block)),)))
            continue
        for full in fillings(block, rows):
            local = dense(block, full)
            if local is not None:
                witnesses.append(Witness("local", (local,)))
                break
        else:
            return None

    pending = set(range(len(blocks)))
    trees = []
    children = [[] for _ in blocks]
    for root in range(len(blocks)):
        if root not in pending:
            continue
        pending.remove(root)
        order = [root]
        for i in order:
            for x in sorted(blocks[i]):
                adjacent = at.pop(x, ())
                for j in adjacent:
                    if j in pending:
                        pending.remove(j)
                        order.append(j)
                        children[i].append((x, j))

        for i in reversed(order):
            result = witnesses[i]
            for x, j in children[i]:
                result = Witness("substitute", (result, x, witnesses[j]))
            witnesses[i] = result
        trees.append(witnesses[root])
    result = trees[0]
    for tree in trees[1:]:
        result = Witness("join", (result, tree))
    return result


def pad(taxa, requirements, dummy):
    """Attach the fresh taxa successively above the root in increasing order."""
    taxa, dummy = set(taxa), set(dummy)
    if taxa & dummy:
        raise ValueError("dummy taxa must be fresh")
    return set(requirements) | {(t, max(dummy.intersection(t)))
                                for t in combinations(sorted(taxa | dummy), 3)
                                if dummy.intersection(t)}
