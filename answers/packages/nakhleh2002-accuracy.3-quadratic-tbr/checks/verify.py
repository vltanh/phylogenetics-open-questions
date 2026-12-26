from itertools import product
from math import inf
from random import Random


def add_edge(graph, x, y):
    graph.setdefault(x, set()).add(y)
    graph.setdefault(y, set()).add(x)


def remove_edge(graph, x, y):
    graph[x].remove(y)
    graph[y].remove(x)


def edges(graph):
    return sorted((x, y) for x in graph for y in graph[x] if x < y)


def merge(left, right, weights):
    a, ac = left
    b, bc = right
    costs = sum(w for x, y, w in zip(a, b, weights) if x & y == 0)
    return tuple((x & y) or (x | y) for x, y in zip(a, b)), ac + bc + costs


def root_messages(graph, columns, weights):
    """Per-edge Fitch summaries using both orientations of each edge."""
    if len(graph) == 1:
        leaf = next(iter(graph))
        return {(leaf,): tuple(c[leaf] for c in columns)}, 0
    table = {}

    def directed(vertex, parent):
        key = vertex, parent
        if key not in table:
            children = graph[vertex] - {parent}
            if children:
                a, b = children
                table[key] = merge(directed(a, vertex), directed(b, vertex), weights)
            else:
                table[key] = tuple(c[vertex] for c in columns), 0
        return table[key]

    masks = {}
    totals = set()
    for u, v in edges(graph):
        mask, score = merge(directed(u, v), directed(v, u), weights)
        masks[u, v] = mask
        totals.add(score)
    assert len(totals) == 1
    return masks, totals.pop()


def detached(graph, x, blocked):
    """Copy one component and suppress its attachment vertex if required."""
    part = {}
    stack = [x]
    while stack:
        u = stack.pop()
        part[u] = graph[u] - {blocked}
        stack.extend(v for v in part[u] if v not in part)
    if len(part) == 1:
        return part, (x,)
    u, v = part[x]
    part[u].remove(x)
    part[v].remove(x)
    del part[x]
    add_edge(part, u, v)
    return part, tuple(sorted((u, v)))


def attach(left, right, a, b):
    graph = {x: set(adj) for x, adj in (left | right).items()}
    roots = []
    for edge in (a, b):
        if len(edge) == 1:
            roots.append(edge[0])
        else:
            x, y = edge
            z = 1 + max(graph)
            remove_edge(graph, x, y)
            add_edge(graph, x, z)
            add_edge(graph, y, z)
            roots.append(z)
    add_edge(graph, *roots)
    return graph


def partition_sites(left, right, count):
    both, left_only, right_only = [], [], []
    for i in range(count):
        var_l = len({x[i] for x in left.values()}) > 1
        var_r = len({y[i] for y in right.values()}) > 1
        if var_l and var_r:
            both.append(i)
        elif var_l:
            left_only.append(i)
        else:
            right_only.append(i)
    return both, left_only, right_only


def compress(masks, constant, unary, coupled, weights):
    best = {}
    for edge, mask in sorted(masks.items()):
        signature = tuple(mask[i] for i in coupled)
        cost = sum(weights[i] for i in unary if mask[i] & constant[i] == 0)
        if signature not in best or cost < best[signature][0]:
            best[signature] = cost, edge
    return best


def mask_loss(a, b, weights):
    return sum(w for x, y, w in zip(a, b, weights) if x & y == 0)


def direct_minimum(left, right, weights):
    return min((x + y + mask_loss(a, b, weights), left_edge, right_edge)
               for a, (x, left_edge) in left.items()
               for b, (y, right_edge) in right.items())


def minplus_minimum(left, right, weights, q):
    signatures = tuple(product(range(1, q + 1), repeat=len(weights)))
    table = {signature: left.get(signature, (inf, ())) for signature in signatures}
    bits = tuple(1 << i for i in range(q.bit_length()))
    for j, w in enumerate(weights):
        next_table = {}
        for context in product(range(1, q + 1), repeat=len(weights) - 1):
            keys = [(*context[:j], mask, *context[j:]) for mask in range(1, q + 1)]
            source = [(inf, ()), *(table[key] for key in keys)]
            contains = {bit: min(source[s] for s in range(1, q + 1) if s & bit)
                        for bit in bits}
            subset_minimum = source.copy()
            for bit in bits:
                for s in range(1, q + 1):
                    if s & bit:
                        subset_minimum[s] = min(subset_minimum[s], subset_minimum[s ^ bit])
            intersects = [(inf, ())]
            for t, key in enumerate(keys, 1):
                low_bit = t & -t
                intersects.append(min(intersects[t ^ low_bit], contains[low_bit]))
                score, edge = subset_minimum[q ^ t]
                next_table[key] = min(intersects[t], (score + w, edge))
        table = next_table
    return min((table[sig][0] + cost, table[sig][1], edge)
               for sig, (cost, edge) in right.items())


def cut_minimum(left, right, columns, weights, q, check_transform):
    lmask, lcost = root_messages(left, columns, weights)
    rmask, rcost = root_messages(right, columns, weights)
    both, left_only, right_only = partition_sites(lmask, rmask, len(weights))
    lm = compress(lmask, next(iter(rmask.values())), left_only, both, weights)
    rm = compress(rmask, next(iter(lmask.values())), right_only, both, weights)
    w = tuple(weights[i] for i in both)
    compressed, a, b = direct_minimum(lm, rm, w)
    exhaustive = min(mask_loss(x, y, weights) for x in lmask.values() for y in rmask.values())
    assert compressed == exhaustive
    if check_transform:
        assert minplus_minimum(lm, rm, w, q)[0] == exhaustive
    combined = attach(left, right, a, b)
    result = lcost + rcost + compressed
    assert root_messages(combined, columns, weights)[1] == result
    return result, combined


def all_split_sets(n):
    """All binary trees as laminar masks avoiding outgroup n-1."""
    def extend(prefix, compatible_masks):
        if len(prefix) == n - 3:
            yield prefix
            return
        for i, a in enumerate(compatible_masks):
            remaining = tuple(b for b in compatible_masks[i + 1:] if a & b in (0, a, b))
            yield from extend((*prefix, a), remaining)

    candidates = tuple(m for m in range(1, (1 << (n - 1)) - 1) if m.bit_count() >= 2)
    yield from extend((), candidates)


def from_splits(splits, n):
    full = (1 << (n - 1)) - 1
    labels = {1 << i: i for i in range(n)}
    labels.update({m: n + i for i, m in enumerate((*splits, full))})
    graph = {}
    for mask, node in labels.items():
        if mask == 1 << (n - 1):
            add_edge(graph, node, labels[full])
        elif mask != full:
            parent = min(m for m in (*splits, full) if m != mask and m & mask == mask)
            add_edge(graph, node, labels[parent])
    return graph


def to_splits(graph, n):
    result = []

    def read(node, parent):
        if node < n:
            return 1 << node
        mask = sum(read(v, node) for v in graph[node] if v != parent)
        if mask.bit_count() < n - 1:
            result.append(mask)
        return mask

    outgroup = n - 1
    read(next(iter(graph[outgroup])), outgroup)
    return tuple(sorted(result))


def graph_moves(graph, columns, weights, q, check_transform):
    best = inf
    spr_best = inf
    best_trees = set()
    for u, v in edges(graph):
        left, a = detached(graph, u, v)
        right, b = detached(graph, v, u)
        score, combined = cut_minimum(left, right, columns, weights, q, check_transform)
        if score < best:
            best, best_trees = score, set()
        if score == best:
            best_trees.add(to_splits(combined, len(columns[0])))
        lm, lc = root_messages(left, columns, weights)
        rm, rc = root_messages(right, columns, weights)
        spr_best = min(spr_best, lc + rc + min(
            *(mask_loss(lm[a], y, weights) for y in rm.values()),
            *(mask_loss(x, rm[b], weights) for x in lm.values()),
        ))
    return best, best_trees, spr_best


def exhaustive_tbr(graph):
    result = []
    for u, v in edges(graph):
        left, _ = detached(graph, u, v)
        right, _ = detached(graph, v, u)
        left_anchors = edges(left) if len(left) > 1 else [(next(iter(left)),)]
        right_anchors = edges(right) if len(right) > 1 else [(next(iter(right)),)]
        result.extend(attach(left, right, a, b) for a, b in product(left_anchors, right_anchors))
    return result


def from_patterns(patterns, n):
    return tuple(tuple(1 << (pattern >> a & 1) for a in range(n)) for pattern in patterns)


def restrict(splits, retained):
    return tuple(sorted({s & retained for s in splits if 2 <= (s & retained).bit_count() < retained.bit_count()}))


def greedy(n, columns, weights):
    # Insertion order [outgroup,0,1,...], with lexicographic mask tie-breaking.
    tree = ()
    for size in range(4, n + 1):
        order = (*range(size - 1), n - 1)
        truncated = tuple(tuple(c[a] for a in order) for c in columns)
        retained = (1 << (size - 2)) - 1
        scored = [(root_messages(from_splits(t, size), truncated, weights)[1], t)
                  for t in all_split_sets(size) if restrict(t, retained) == tree]
        tree = min(scored)[1]
    return tree


def seven_taxon_example():
    columns, weights = zip(*[(9, 2), (15, 4), (17, 1), (19, 2), (20, 4), (21, 4),
                             (23, 8), (29, 2), (33, 7), (34, 3), (35, 4), (39, 4),
                             (45, 5), (46, 12), (53, 7), (60, 11), (61, 4), (62, 4)])
    columns = from_patterns(columns, 7)
    start = greedy(7, columns, weights)
    assert start == (20, 21, 23, 40)
    scores = [(root_messages(from_splits(t, 7), columns, weights)[1], t)
              for t in all_split_sets(7)]
    assert len(scores) == 945
    winners = [t for c, t in scores if c == 172]
    assert winners == [(17, 21, 53, 61)]
    start_graph = from_splits(start, 7)
    best, best_trees, spr = graph_moves(start_graph, columns, weights, 3, False)
    ecr = min(c for c, t in scores if len(set(start) & set(t)) >= 2)
    assert min(scores)[0] == best == 172 and best_trees == set(winners)
    assert dict((t, c) for c, t in scores)[start] == 189
    assert min(spr, ecr) == 173
    print(f"Seven leaves: greedy 189, SPR {spr}, 2-ECR {ecr}, unique optimal TBR 172.")


def check_random():
    rng = Random(42)
    for n in range(4, 9):
        universe = list(all_split_sets(n))
        for _ in range(6):
            graph = from_splits(rng.choice(universe), n)
            columns = tuple(tuple(1 << rng.randrange(3) for _ in range(n)) for _ in range(4))
            weights = (1, 2, 3, 4)
            best, _, _ = graph_moves(graph, columns, weights, 7, True)
            assert best == min(root_messages(g, columns, weights)[1] for g in exhaustive_tbr(graph))
    print("Min-plus and signature scoring verified against explicit TBR cuts and reconnections.")


if __name__ == "__main__":
    seven_taxon_example()
    check_random()
