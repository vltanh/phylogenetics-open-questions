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

    def visit(u, parent):
        seen[u] = low[u] = len(seen)
        for v in sorted(adj[u]):
            if v not in seen:
                edges.append((u, v))
                visit(v, u)
                low[u] = min(low[u], low[v])
                if low[v] >= seen[u]:
                    block = set()
                    while True:
                        e = edges.pop()
                        block.update(e)
                        if e == (u, v):
                            break
                    blocks.append(frozenset(block))
            elif v != parent and seen[v] < seen[u]:
                edges.append((u, v))
                low[u] = min(low[u], seen[v])

    for u in sorted(adj):
        if u not in seen:
            visit(u, None)
            if not adj[u]:
                blocks.append(frozenset([u]))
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

    visited = set()
    def grow(i):
        visited.add(i)
        result = witnesses[i]
        for x in sorted(blocks[i]):
            for j in at[x]:
                if j not in visited:
                    result = Witness("substitute", (result, x, grow(j)))
        return result

    trees = [grow(i) for i in range(len(blocks)) if i not in visited]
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
