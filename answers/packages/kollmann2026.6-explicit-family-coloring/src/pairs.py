"""Polynomial matching for ordinary pairs and a boundary algorithm for mixed pairs."""

from collections import Counter, defaultdict, deque
from itertools import combinations_with_replacement, product


def _prepare(tree, requests, budget):
    if not isinstance(budget, int) or budget < 0:
        raise ValueError("expected a nonnegative budget")
    labels = []
    for node in tree.nodes:
        if isinstance(node, tuple):
            labels.append(labels[node[0]] | labels[node[1]])
        else:
            labels.append(frozenset([node]))
    demands, singletons = {}, {}
    for target, survive in requests:
        target = frozenset(target)
        if not isinstance(survive, bool) or not 1 <= len(target) <= 2 or not target <= tree.labels:
            raise ValueError("expected a singleton or a pair of leaves and a Boolean mode")
        if len(target) == 1:
            x, = target
            singletons[x] = survive or singletons.get(x, False)
            continue
        v = len(labels) - 1
        while True:
            left, right = tree.nodes[v]
            if target <= labels[left]:
                v = left
            elif target <= labels[right]:
                v = right
            else:
                break
        a, = labels[left] & target
        b, = labels[right] & target
        demands[v, a, b] = survive or demands.get((v, a, b), False)
    split = defaultdict(list)
    for (v, a, b), survive in demands.items():
        split[v].append((a, b, survive))
    required = {x for x, mode in singletons.items() if mode}
    return labels, split, required, min(budget, len(demands) + len(singletons))


def _matching(choices):
    """Augment along alternating paths from each unassigned job."""
    taken, assigned = {}, {}
    for start in sorted(choices, key=lambda j: len(choices[j])):
        queue, seen = deque([start]), {start}
        source, free = {}, None
        while queue and free is None:
            job = queue.popleft()
            for slot in choices[job]:
                if slot in source:
                    continue
                source[slot] = job
                if slot not in taken:
                    free = slot
                    break
                other = taken[slot]
                if other not in seen:
                    seen.add(other)
                    queue.append(other)
        if free is None:
            return None
        while free is not None:
            job = source[free]
            old = assigned.get(job)
            taken[free] = job
            assigned[job] = free
            free = old
    return assigned


def _align(rows, wanted):
    groups = defaultdict(list)
    for row in rows:
        groups[row[1]].append(row)
    fixed = {i: groups[label].pop() for i, label in wanted.items()}
    extra = [row for group in groups.values() for row in group]
    return [fixed[i] if i in fixed else extra.pop() for i in range(len(rows))]


def ordinary_pairs(tree, targets, budget):
    """Return a cover using at most budget rows, or None if there is no cover."""
    targets = tuple(targets)
    labels, split, _, k = _prepare(tree, ((a, False) for a in targets), budget)
    if not k:
        return None if targets else ()
    root = len(labels) - 1
    choices = {}
    stack = [(root, {})]
    while stack:
        v, lower = stack.pop()
        node = tree.nodes[v]
        if not isinstance(node, tuple):
            continue
        if len(split[v]) > k:
            return None
        for i, (x, y, _) in enumerate(split[v]):
            choices[v, i] = [(a, r) for a in (x, y) for r in range(lower.get(a, 0), k)]
        degree = Counter(x for a, b, _ in split[v] for x in (a, b))
        bound = {x: max(lower.get(x, 0), degree[x]) for x in labels[v]}
        for i in range(len(split[v]), k):
            choices[v, i] = [(x, r) for x in labels[v] for r in range(bound[x], k)]
        stack.extend((child, bound) for child in node)
    slots = _matching(choices)
    if slots is None:
        return None
    pools = {}
    for v, node in enumerate(tree.nodes):
        if not isinstance(node, tuple):
            pools[v] = [((), node)] * k
            continue
        a, b = node
        left, right = {}, {}
        for i, (x, y, _) in enumerate(split[v]):
            left[i], right[i] = x, y
        for i in range(len(split[v]), k):
            label, _ = slots[v, i]
            if label in labels[a]:
                left[i] = label
            else:
                right[i] = label
        rows = []
        for i, ((s, x), (t, y)) in enumerate(zip(
                _align(pools.pop(a), left), _align(pools.pop(b), right), strict=True)):
            lost, _ = slots[v, i]
            assert lost in (x, y)
            winner = y if lost == x else x
            rows.append((s + t + ((lost, winner),), winner))
        pools[v] = rows
    return tuple(dict.fromkeys(s for s, _ in pools[root]))


def winner_vectors(tree, requests, budget):
    """Use a table of survivor vectors. Each request is (label subset, survival)."""
    requests = tuple(requests)
    labels, split, required, k = _prepare(tree, requests, budget)
    if not k:
        return None if requests else ()
    if len(required) > k or any(len(edges) > k for edges in split.values()):
        return None
    root = len(labels) - 1
    names = tuple(node for node in tree.nodes if not isinstance(node, tuple))
    for global_row in combinations_with_replacement(names, k):
        if not required.issubset(global_row):
            continue
        table = []
        for v, node in enumerate(tree.nodes):
            if not isinstance(node, tuple):
                table.append({(node,) * k: None})
                continue
            states = {}
            a, b = node
            for l, r in product(table[a], table[b]):
                if any(not any(x == left and y == right and
                               (not s or z in (x, y))
                               for left, right, z in zip(l, r, global_row, strict=True))
                       for x, y, s in split[v]):
                    continue
                # A global winner that belongs to a subtree must win there.
                candidates = ((z,) if z in labels[v] and z in (x, y)
                              else () if z in labels[v] else (x, y)
                              for x, y, z in zip(l, r, global_row, strict=True))
                for vector in product(*candidates):
                    states.setdefault(vector, (l, r))
            table.append(states)
            if not states:
                break
        if len(table) != len(labels) or global_row not in table[root]:
            continue
        bits = [{} for _ in range(k)]
        stack = [(root, global_row)]
        while stack:
            v, state = stack.pop()
            prev = table[v][state]
            if prev is not None:
                l, r = prev
                stack.extend(zip(tree.nodes[v], (l, r), strict=True))
                for i, x in enumerate(state):
                    bits[i][v] = x == r[i]
        return tuple(dict.fromkeys(tree.sequence(o)[0] for o in bits))
    return None


def _selection(remaining):
    """Choose counts of unmarked winners. All marked rows must win."""
    groups = [(key, rows) for key, rows in remaining.items() if rows]
    choices = [(len(rows),) if key[1] else range(len(rows) + 1) for key, rows in groups]
    for counts in product(*choices):
        winners, losers = [], []
        for (_, group), n in zip(groups, counts, strict=True):
            winners.extend(group[:n])
            losers.extend(group[n:])
        yield winners, losers


def _combine(left, right, edges, names):
    # A row is (sequence, winner, marked). Assign distinct rows to crossing requests.
    actions = [((True, True), (False, True)) if required else
               ((True, True), (False, True), (True, False), (False, False))
               for _, _, required in edges]
    for pattern in product(*actions):
        lpool, rpool = defaultdict(list), defaultdict(list)
        for pool, rows in ((lpool, left), (rpool, right)):
            for row in rows:
                pool[names.get(row[1], -1), row[2]].append(row)
        fixed = []
        for (x, y, _), (win_left, flag) in zip(edges, pattern, strict=True):
            a, b = (names[x], flag and win_left), (names[y], flag and not win_left)
            if not lpool[a] or not rpool[b]:
                break
            fixed.append((lpool[a].pop(), rpool[b].pop(), win_left))
        else:
            for (aw, al), (bw, bl) in product(_selection(lpool), _selection(rpool)):
                if len(aw) != len(bl):
                    continue
                plan = fixed + [(a, b, True) for a, b in zip(aw, bl, strict=True)]
                plan.extend((a, b, False) for a, b in zip(al, bw, strict=True))
                rows = []
                for (s, x, f), (t, y, g), win_left in plan:
                    pair = (y, x) if win_left else (x, y)
                    rows.append((s + t + (pair,), pair[1], f or g))
                yield rows


def mixed_pairs(tree, requests, budget):
    """Budget-parameterized decision and witness construction by boundary counts."""
    requests = tuple(requests)
    labels, split, required, k = _prepare(tree, requests, budget)
    if not k:
        return None if requests else ()
    if len(required) > k or any(len(edges) > k for edges in split.values()):
        return None
    names = {x: i for i, x in enumerate(tree.nodes) if not isinstance(x, tuple)}
    live = [set() for _ in tree.nodes]
    for v in reversed(range(len(tree.nodes))):
        if len(live[v]) > k:
            return None
        node = tree.nodes[v]
        if isinstance(node, tuple):
            a, b = node
            live[a].update(live[v] & labels[a])
            live[b].update(live[v] & labels[b])
            for x, y, _ in split[v]:
                live[a].add(x)
                live[b].add(y)

    tables = {}
    for v, node in enumerate(tree.nodes):
        if isinstance(node, tuple):
            a, b = node
            lhs, rhs = tables.pop(a), tables.pop(b)
            # Only the two child boundaries are used when selecting a crossing pair.
            active = {x: names[x] for x in live[a] | live[b]}
            candidates = (rows for left, right in product(lhs.values(), rhs.values())
                          for rows in _combine(left, right, split[v], active))
        else:
            candidates = ([((), node, i < count) for i in range(k)]
                          for count in range(int(node in required), k + 1))

        table = {}
        for rows in candidates:
            if not live[v] <= {x for _, x, _ in rows}:
                continue
            key = tuple(sorted((names[x] if x in live[v] else -1, mark)
                               for _, x, mark in rows))
            table.setdefault(key, rows)
        if not table:
            return None
        tables[v] = table
    rows = table.get(((-1, True),) * k)
    return None if rows is None else tuple(dict.fromkeys(s for s, _, _ in rows))
