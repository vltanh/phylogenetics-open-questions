"""Exact parsimony and RF profiles for oriented unrooted SPR prunes."""

from collections import deque
from collections.abc import Sequence
from dataclasses import dataclass
from math import inf

# Taxa have labels 0 through n-1. Internal labels are at least n.
Tree = dict[int, set[int]]
Edge = tuple[int, int]
Vector = tuple[int | float, ...]


@dataclass(frozen=True)
class Column:
    allowed: tuple[int, ...]
    weight: int = 1


@dataclass(frozen=True)
class Prune:
    subtree: Tree
    backbone: Tree
    root: int
    attachment: int
    home: Edge


@dataclass(frozen=True)
class Placement:
    edge: Edge
    radius: int
    score: int
    guide_distance: int | None


def edge(a: int, b: int) -> Edge:
    return (a, b) if a < b else (b, a)


def edges(tree: Tree) -> list[Edge]:
    return [(u, v) for u in tree for v in tree[u] if u < v]


def copy_tree(tree: Tree) -> Tree:
    return {u: set(neighbors) for u, neighbors in tree.items()}


def rooted_order(tree: Tree, root: int) -> tuple[list[int], dict[int, int | None]]:
    order = [root]
    parent: dict[int, int | None] = {root: None}
    for u in order:
        for v in tree[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)
    return order, parent


def cut(tree: Tree, u: int, v: int) -> Prune:
    if v not in tree[u] or len(tree[v]) != 3:
        raise ValueError("An oriented prune must leave a receiving component with an edge.")
    whole = copy_tree(tree)
    whole[u].remove(v)
    whole[v].remove(u)
    nodes, _ = rooted_order(whole, u)
    subtree = {a: whole.pop(a) for a in nodes}
    a, b = whole.pop(v)
    for x, y in [(a, b), (b, a)]:
        whole[x].remove(v)
        whole[x].add(y)
    return Prune(subtree, whole, u, v, edge(a, b))


def graft(prune: Prune, position: Edge) -> Tree:
    tree = copy_tree(prune.backbone)
    tree.update(copy_tree(prune.subtree))
    a, b = position
    v = prune.attachment
    tree[a].remove(b)
    tree[b].remove(a)
    tree[v] = {a, b, prune.root}
    for u in tree[v]:
        tree[u].add(v)
    return tree


def state_costs(
    tree: Tree, node: int, exclude: int | None, column: Column, q: int,
    incoming: dict[tuple[int, int], Vector],
) -> Vector:
    observed = column.allowed[node] if node < len(column.allowed) else (1 << q) - 1
    terms = [incoming[neighbor, node] for neighbor in tree[node] if neighbor != exclude]
    return tuple(
        sum(item[s] for item in terms) if observed & (1 << s) else inf
        for s in range(q)
    )


def across_edge(cost: Vector) -> Vector:
    extra = min(cost) + 1
    return tuple(min(value, extra) for value in cost)


def messages(tree: Tree, root: int, column: Column, q: int) -> dict[tuple[int, int], Vector]:
    order, parent = rooted_order(tree, root)
    incoming = {}
    for u in reversed(order[1:]):
        v = parent[u]
        incoming[u, v] = across_edge(state_costs(tree, u, v, column, q, incoming))
    for u in order:
        for v in tree[u]:
            if v != parent[u]:
                incoming[u, v] = across_edge(state_costs(tree, u, v, column, q, incoming))
    return incoming


def attachment_scores(prune: Prune, positions: list[Edge], columns: Sequence[Column], q: int) -> list[int]:
    totals = [0] * len(positions)
    for column in columns:
        below = messages(prune.subtree, prune.root, column, q)
        child = across_edge(state_costs(prune.subtree, prune.root, None, column, q, below))
        main = messages(prune.backbone, positions[0][0], column, q)
        for i, (a, b) in enumerate(positions):
            join = min(x + y + z for x, y, z in zip(main[a, b], main[b, a], child))
            totals[i] += column.weight * int(join)
    return totals


def split_masks(tree: Tree, taxa: int) -> tuple[dict[tuple[int, int], int], int]:
    root = next(iter(tree))
    order, parent = rooted_order(tree, root)
    below = {u: (1 << u if u < taxa else 0) for u in tree}
    for u in reversed(order[1:]):
        below[parent[u]] |= below[u]
    total = below[root]
    result = {}
    for u in order[1:]:
        v = parent[u]
        result[u, v] = below[u]
        result[v, u] = below[u] ^ total
    return result, total


def canonical(mask: int, total: int) -> int:
    return min(mask, mask ^ total)


def nontrivial_splits(tree: Tree, taxa: int) -> set[int]:
    directed, total = split_masks(tree, taxa)
    return {canonical(directed[u, v], total) for u, v in edges(tree)
            if min(directed[u, v].bit_count(), directed[v, u].bit_count()) >= 2}


def read_distances(
    prune: Prune, taxa: int, original_splits: set[int], guide: set[int] | None
) -> dict[Edge, tuple[int, int | None]]:
    backbone = prune.backbone
    masks = split_masks(backbone, taxa)[0] if guide is not None else {}
    whole = (1 << taxa) - 1
    detached = sum(1 << u for u in prune.subtree if u < taxa)
    initial_guide = None if guide is None else taxa - 3 - len(original_splits & guide)
    result = {prune.home: (0, initial_guide)}
    todo = deque([prune.home])
    while todo:
        a, b = todo.popleft()
        old_radius, old_guide = result[a, b]
        for x, center in ((a, b), (b, a)):
            for y in backbone[center] - {x}:
                nxt = edge(center, y)
                if nxt in result:
                    continue
                new_guide = old_guide
                if guide is not None:
                    removed = canonical(masks[x, center] | detached, whole)
                    inserted = canonical(masks[y, center] | detached, whole)
                    new_guide = old_guide + int(removed in guide) - int(inserted in guide)
                result[nxt] = (old_radius + 1, new_guide)
                todo.append(nxt)
    return result


def placement_profile(
    prune: Prune, columns: Sequence[Column], q: int, taxa: int,
    original_splits: set[int], guide: set[int] | None = None,
) -> list[Placement]:
    positions = edges(prune.backbone)
    scores = attachment_scores(prune, positions, columns, q)
    distances = read_distances(prune, taxa, original_splits, guide)
    return [Placement(e, radius, score, d)
            for e, score in zip(positions, scores) for radius, d in (distances[e],)]


def nearest_improving_step(
    tree: Tree, columns: Sequence[Column], q: int, guide_tree: Tree | None = None,
    diversify: bool = False,
) -> tuple[Tree, Placement] | None:
    """Prefer nearest improvement, optionally diversify equal-score trees."""
    if diversify and guide_tree is None:
        raise ValueError("Diversification requires a fixed reference tree.")
    taxa = sum(len(neighbors) == 1 for neighbors in tree.values())
    original = nontrivial_splits(tree, taxa)
    guide = None if guide_tree is None else nontrivial_splits(guide_tree, taxa)
    best = None
    for a, b in edges(tree):
        for u, v in ((a, b), (b, a)):
            if len(tree[v]) == 1:
                continue
            prune = cut(tree, u, v)
            placements = placement_profile(prune, columns, q, taxa, original, guide)
            incumbent = next(row for row in placements if row.radius == 0)
            for row in placements:
                if row.score < incumbent.score:
                    key = (0, row.radius, row.score, row.guide_distance or 0, u, v, row.edge)
                elif diversify and row.score == incumbent.score and row.guide_distance > incumbent.guide_distance:
                    key = (1, -row.guide_distance, row.radius, row.score, u, v, row.edge)
                else:
                    continue
                if best is None or key < best[0]:
                    best = (key, prune, row)
    return None if best is None else (graft(best[1], best[2].edge), best[2])
