"""Metric-SP seeds assembled from weighted small alignment bags."""
from itertools import combinations, product
from math import log
from random import Random

GAP = None


def indel_metric(a, b):
    if a == b:
        return 0
    if a is GAP or b is GAP:
        return 1
    return 2


def row_projection(alignment, rows):
    columns = [tuple(col[i] for i in rows) for col in zip(*alignment)]
    columns = [col for col in columns if any(x is not GAP for x in col)]
    return tuple(tuple(col[i] for col in columns) for i in range(len(rows)))


def sp_cost(alignment, distance):
    return sum(distance(a, b) for column in zip(*alignment) for a, b in combinations(column, 2))


def weighted_alignment(words, pair_weights, distance):
    """Optimize the supplied small weighted-SP problem exactly."""
    n = len(words)
    lengths = tuple(map(len, words))
    initial = (0,) * n
    scores = {initial: 0}
    backs = {}
    weighted_pairs = tuple((a, b, w) for (a, b), w in pair_weights.items() if w)
    masks = [(mask, tuple(i for i in range(n) if mask & (1 << i)))
             for mask in range(1, 1 << n)]
    for x in product(*(range(length + 1) for length in lengths)):
        if x == lengths:
            continue
        available = sum(1 << i for i, index in enumerate(x) if index < lengths[i])
        for mask, chosen in masks:
            if mask & available != mask:
                continue
            column = tuple(words[i][index] if mask & (1 << i) else GAP
                           for i, index in enumerate(x))
            y = tuple(index + (i in chosen) for i, index in enumerate(x))
            cost = scores[x] + sum(w * distance(column[a], column[b])
                                   for a, b, w in weighted_pairs)
            if y not in scores or cost < scores[y]:
                scores[y] = cost
                backs[y] = x, column
    cols, x = [], lengths
    while x != initial:
        x, col = backs[x]
        cols.append(col)
    return scores[lengths], tuple(tuple(row) for row in zip(*reversed(cols))) or tuple(
        () for _ in words)


def incidence_tree(n, bags):
    if not bags or any(len(set(B)) != len(B) or len(B) < 2 for B in bags):
        raise ValueError("Use one or more bags, each with several distinct rows")
    graph = [[] for _ in range(n + len(bags))]
    for b, bag in enumerate(bags, n):
        for i in bag:
            if not 0 <= i < n:
                raise ValueError("Bag includes an out-of-range row")
            graph[i].append(b)
            graph[b].append(i)
    if sum(map(len, bags)) != len(graph) - 1:
        raise ValueError("The incidence graph must be a tree")
    seen = {0}
    order = [0]
    for vertex in order:
        for v in graph[vertex]:
            if v not in seen:
                seen.add(v)
                order.append(v)
    if len(order) != len(graph):
        raise ValueError("The incidence graph must be connected")
    return graph


def routing_weights(n, bags, graph=None):
    graph = incidence_tree(n, bags) if graph is None else graph
    parent, order = {0: None}, [0]
    for x in order:
        for v in graph[x]:
            if v != parent[x]:
                parent[v] = x
                order.append(v)
    subtree = [int(i < n) for i in range(len(graph))]
    for x in reversed(order[1:]):
        subtree[parent[x]] += subtree[x]
    all_weights = []
    for bag_node, bag in enumerate(bags, n):
        sides = [n - subtree[bag_node] if v == parent[bag_node] else subtree[v] for v in bag]
        all_weights.append({(a, b): sides[a] * sides[b] for a, b in combinations(range(len(bag)), 2)})
    return all_weights


def glue(left, right, pivot):
    """Merge two row dictionaries with exactly one shared row."""
    tokens = tuple(x for x in left[pivot] if x is not GAP)
    if tokens != tuple(x for x in right[pivot] if x is not GAP):
        raise ValueError("The shared row must represent the same word")

    def split(rows):
        names = tuple(rows)
        center = names.index(pivot)
        slots, letters = [[]], []
        for col in zip(*(rows[name] for name in names)):
            if col[center] is GAP:
                slots[-1].append(dict(zip(names, col)))
            else:
                letters.append(dict(zip(names, col)))
                slots.append([])
        return slots, letters

    left_slots, left_letters = split(left)
    right_slots, right_letters = split(right)
    out = {i: [] for i in left.keys() | right.keys()}

    def emit(col):
        for i in out:
            out[i].append(col.get(i, GAP))

    for i in range(len(tokens) + 1):
        for col in left_slots[i] + right_slots[i]:
            emit(col)
        if i < len(tokens):
            emit({**left_letters[i], **right_letters[i]})
    return {i: tuple(row) for i, row in out.items()}


def assemble(n, bags, local_alignments, graph=None):
    graph = incidence_tree(n, bags) if graph is None else graph
    order = [(n, None)]
    merged = {}
    for node, parent in order:
        order.extend((other, node) for other in graph[node] if other != parent)
        if node < n:
            continue
        bag = node - n
        rows = dict(zip(bags[bag], local_alignments[bag]))
        merged = rows if parent is None else glue(merged, rows, parent)
    return tuple(merged[i] for i in range(n))


def bag_seed(words, bags, distance):
    graph = incidence_tree(len(words), bags)
    weights = routing_weights(len(words), bags, graph)
    optima = [weighted_alignment(tuple(words[i] for i in bag), w, distance)
              for bag, w in zip(bags, weights)]
    result = assemble(len(words), bags, [a for _, a in optima], graph)
    return result, sum(cost for cost, _ in optima)


def path_seed(words, order, width, distance):
    """Best routing bound over contiguous bag partitions of a fixed guide order."""
    n = len(words)
    if n < 2 or width < 2 or set(order) != set(range(n)) or len(order) != n:
        raise ValueError("The block size must be at least two and the guide must order all rows")
    best, previous, solutions = {0: 0}, {}, {}
    for b in range(1, n):
        for a in range(max(0, b - width + 1), b):
            bag = tuple(order[a:b + 1])
            sides = (a + 1,) + (1,) * (b - a - 1) + (n - b,)
            weights = {(i, j): sides[i] * sides[j] for i, j in combinations(range(len(bag)), 2)}
            value, local = weighted_alignment(tuple(words[i] for i in bag), weights, distance)
            candidate = best[a] + value
            if b not in best or candidate < best[b]:
                best[b], previous[b], solutions[b] = candidate, a, (bag, local)
    bags, locals_, j = [], [], n - 1
    while j > 0:
        bag, local = solutions[j]
        bags.append(bag)
        locals_.append(local)
        j = previous[j]
    bags, locals_ = tuple(reversed(bags)), tuple(reversed(locals_))
    return assemble(n, bags, locals_), best[n - 1], bags


def retain_anneal(words, seeds, distance, temperatures, random_seed):
    """Row-preserving adjacent-gap proposals and best-incumbent output."""
    if not words or not seeds:
        raise ValueError("Supply words and at least one alignment seed")
    n, width = len(words), sum(map(len, words))
    if any(len(candidate) != n or
           tuple(tuple(x for x in row if x is not GAP) for row in candidate) != tuple(words) or
           len(set(map(len, candidate))) != 1 or len(candidate[0]) > width
           for candidate in seeds):
        raise ValueError("Every candidate must align the given words within the full width cap")
    seed = min(seeds, key=lambda A: sp_cost(A, distance))
    current = [list(row) + [GAP] * (width - len(row)) for row in seed]
    best = current_score = sp_cost(seed, distance)
    snapshot = tuple(tuple(row) for row in current)
    rng = Random(random_seed)
    for temperature in temperatures:
        if width < 2:
            break
        i, j = rng.randrange(n), rng.randrange(width - 1)
        a, b = current[i][j:j + 2]
        if (a is GAP) == (b is GAP):
            continue
        delta = sum(distance(b, row[j]) + distance(a, row[j + 1]) -
                    distance(a, row[j]) - distance(b, row[j + 1])
                    for k, row in enumerate(current) if k != i)
        if delta <= 0 or (temperature > 0 and log(1 - rng.random()) < -delta / temperature):
            current[i][j], current[i][j + 1] = b, a
            current_score += delta
            if current_score < best:
                best, snapshot = current_score, tuple(tuple(row) for row in current)
    return row_projection(snapshot, tuple(range(n))), best


def cyclic_words(heavy):
    """Seven rows, disjoint modules, and two distinct articulation rows."""
    rows = [[] for _ in range(7)]
    for b, bag in enumerate(((0, 1, 2), (2, 3, 4), (4, 5, 6))):
        for module, sizes in enumerate(((heavy, 1, heavy), (1, heavy, heavy))):
            A, B, C = ((b, module, i) for i in range(3))
            a, c, d = ((letter,) * length for letter, length in zip((A, B, C), sizes))
            for row, piece in zip(bag, (a + c, c + d, d + a)):
                rows[row].extend(piece)
    return tuple(tuple(row) for row in rows)


def interaction_graph(words, distance):
    """Join two rows if some letter pair can reduce their all-singleton cost."""
    graph = [set() for _ in words]
    letters = tuple(set(row) for row in words)
    for i, j in combinations(range(len(words)), 2):
        if any(distance(a, b) < distance(a, GAP) + distance(b, GAP)
               for a in letters[i] for b in letters[j]):
            graph[i].add(j)
            graph[j].add(i)
    return graph


def articulation_bags(graph):
    """Return each connected component and its biconnected vertex bags."""
    depth, low, stack = {}, {}, []

    for root in range(len(graph)):
        if root in depth:
            continue
        depth[root] = low[root] = len(depth)
        parent = {root: None}
        frames, members, bags = [(root, iter(sorted(graph[root])))], [root], []
        while frames:
            u, neighbors = frames[-1]
            v = next(neighbors, None)
            if v is None:
                frames.pop()
                p = parent[u]
                if p is not None:
                    low[p] = min(low[p], low[u])
                    if low[u] >= depth[p]:
                        vertices = set()
                        while True:
                            edge = stack.pop()
                            vertices.update(edge)
                            if edge == (p, u):
                                break
                        bags.append(tuple(sorted(vertices)))
            elif v != parent[u]:
                if v not in depth:
                    parent[v] = u
                    depth[v] = low[v] = len(depth)
                    members.append(v)
                    stack.append((u, v))
                    frames.append((v, iter(sorted(graph[v]))))
                elif depth[v] < depth[u]:
                    stack.append((u, v))
                    low[u] = min(low[u], depth[v])
        yield tuple(sorted(members)), tuple(bags)


def exact_interaction_seed(words, width, distance):
    """Return the global optimum when every interaction block fits the width."""
    components = tuple(articulation_bags(interaction_graph(words, distance)))
    if any(len(bag) > width for _, bags in components for bag in bags):
        return None
    rows = [[] for _ in words]
    for group, bags in components:
        idx = {v: i for i, v in enumerate(group)}
        if not bags:
            alignment = (words[group[0]],)
        else:
            local_parts = []
            for bag in bags:
                local_weights = {(i, j): 1 for i, j in combinations(range(len(bag)), 2)}
                _, alignment = weighted_alignment(tuple(words[v] for v in bag), local_weights, distance)
                local_parts.append(alignment)
            relabeled = tuple(tuple(idx[v] for v in bag) for bag in bags)
            alignment = assemble(len(group), relabeled, local_parts)
        for i, out in enumerate(rows):
            out.extend(alignment[idx[i]] if i in idx else (GAP,) * len(alignment[0]))
    return tuple(tuple(row) for row in rows)
