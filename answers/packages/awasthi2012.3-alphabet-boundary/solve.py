"""Deterministic additive approximation for unordered characters."""

import json
import sys
from itertools import combinations, product


def dist(a, b):
    return sum(x != y for x, y in zip(a, b, strict=True))


def crosses(x, y):
    return bool((x & y) and (x - y) and (y - x))


def factors(col):
    """Root at row zero. The last candidate is the union, when present."""
    parts = [frozenset(i for i, v in enumerate(col) if v == a)
             for a in sorted(set(col) - {col[0]})]
    if len(parts) == 2:
        parts.append(parts[0] | parts[1])
    return parts


def choose(opts):
    """Select compatible factors by closure in the implication graph."""
    ids = [(i, j) for i, a in opts.items() for j in range(len(a))]
    pos = {key: h+1 for h, key in enumerate(ids)}
    arc = {s*h: set() for h in pos.values() for s in (1, -1)}
    for i, a in opts.items():
        if len(a) == 1:
            p = pos[i, 0]
            arc[-p].add(p)
    for (i, j), (u, v) in combinations(ids, 2):
        p, q = pos[i, j], pos[u, v]
        if i == u:
            arc[-p].add(q)
            arc[-q].add(p)
        elif crosses(opts[i][j], opts[u][v]):
            arc[p].add(-q)
            arc[q].add(-p)

    def close(lit):
        trial, todo = set(), [lit]
        while todo:
            a = todo.pop()
            if -a in fixed or -a in trial:
                return None
            if a not in fixed and a not in trial:
                trial.add(a)
                todo.extend(sorted(arc[a]))
        return trial

    fixed = set()
    for (i, j), p in pos.items():
        trial = close(p)
        if trial is None and len(opts[i]) > 1:
            trial = close(-p)
        if trial is None:
            return None
        fixed |= trial
    return {i: [a[j] for j in range(len(a)) if pos[i, j] in fixed][:2]
            for i, a in opts.items()}


def reduce_groups(opts, selected):
    """Try the simultaneous root-centred switch for each selected union."""
    while True:
        unions = {a[2] for i, a in opts.items() if len(a) == 3 and a[2] in selected[i]}
        for z in sorted(unions, key=lambda u: (len(u), sorted(u))):
            trial = selected.copy()
            for i, a in opts.items():
                if len(a) == 3 and z == a[2] and z in selected[i]:
                    trial[i] = a[:2]
            sets = set().union(*trial.values())
            if not any(crosses(x, y) for x, y in combinations(sets, 2)):
                selected = trial
                break
        else:
            return selected


def backbone(cols):
    opts = {i: factors(a) for i, a in enumerate(cols) if len(set(a)) <= 3}
    while (sel := choose(opts)) is None:
        for subset in (g for k in (2, 3) for g in combinations(opts, k)):
            if choose({i: opts[i] for i in subset}) is None:
                for i in subset:
                    del opts[i]
                break
        else:
            raise AssertionError("Missing incompatible subprofile")
    sel = reduce_groups(opts, sel)
    return sel, [i for i in range(len(cols)) if i not in opts]


def hierarchy(root, sel):
    sets = {root} | {frozenset([i]) for i in root}
    sets.update(s for a in sel.values() for s in a)
    nodes = sorted(sets, key=lambda u: (len(u), sorted(u)))
    edges = {u: [] for u in nodes}
    for child in nodes[:-1]:
        parent = next(v for v in nodes if child < v)
        edges[parent].append(child)
    return edges


def mst(words):
    """Root the residual minimum spanning tree at the outgroup word."""
    parent = {}
    found = [words[0]]
    while len(found) < len(set(words)):
        _, a, b = min((dist(a, b), a, b) for a in found for b in set(words) - set(found))
        parent[b] = a
        found.append(b)
    down = {a: {a} for a in found}
    for a in reversed(found[1:]):
        down[parent[a]].update(down[a])
    return parent, down


def least(tree, words, side):
    """Minimize mixed vertices, then ones. Each vertex has an incoming port."""
    def combine(v, bit, choices, toll):
        if any(z is None for z in choices):
            return None
        ones = set().union(*(s for _, s in choices))
        if bit:
            ones.add(v)
        return toll + sum(k for k, _ in choices), ones

    def best(candidates):
        return min((z for z in candidates if z is not None), key=lambda z: (z[0], len(z[1])))

    table = {i: [(0, set()) if words[i] not in side else None,
                 (0, {i}) if words[i] in side else None] for i in range(len(words))}
    for v, kids in tree.items():
        ports = kids or [next(iter(v))]
        table[v] = []
        free = [best(table[w]) for w in ports]
        for b in (0, 1):
            same = [table[w][b] for w in ports]
            table[v].append(best([combine(v, b, same, 0), combine(v, b, free, 1)]))
    return best(table[next(reversed(tree))])


def solve(taxa):
    """Return a labelled tree, terminal indices and certified construction costs."""
    if not taxa or len({len(x) for x in taxa}) != 1:
        raise ValueError("Expected nonempty equal-width rows")
    cols = list(zip(*taxa))
    n = len(taxa)
    root = frozenset(range(n))
    sel, residual = backbone(cols)
    tree = hierarchy(root, sel)
    words = [tuple(row[i] for i in residual) for row in taxa]
    parent, down = mst(words)
    cuts = {a: least(tree, words, down[a]) for a in parent}
    positions = {}
    for port in list(tree) + list(range(n)):
        word = words[0]
        for a, b in parent.items():
            if port in cuts[a][1]:
                assert word == b
                word = a
        positions[port] = word
    assert all(positions[i] == words[i] for i in range(n))
    labels, edges, idx = [], [], {}
    terminals = [None]*n
    for v, kids in tree.items():
        ports = [v] + (kids or [next(iter(v))])
        used = {positions[z] for z in ports}
        local = []
        for a, b in parent.items():
            if any(x in down[a] for x in used) and any(x not in down[a] for x in used):
                local.append((a, b))
        active = used.union(*local)
        base = list(taxa[0])
        for i, chosen in sel.items():
            # A factor containing v is active on the path to this vertex.
            for s in sorted(chosen, key=len, reverse=True):
                if v <= s:
                    others = set().union(*(a for a in chosen if a < s))
                    base[i] = cols[i][min(s - others)]
        for a in sorted(active):
            row = base[:]
            for i, x in zip(residual, a, strict=True):
                row[i] = x
            idx[v, a] = len(labels)
            labels.append(row)
        for a, b in local:
            edges.append([idx[v, a], idx[v, b]])
        for w in kids:
            a = positions[w]
            edges.append([idx[v, a], idx[w, a]])
        if not kids:
            i = next(iter(v))
            terminals[i] = idx[v, words[i]]
    length = sum(dist(labels[u], labels[v]) for u, v in edges)
    price = sum(dist(a, b)*cuts[a][0] for a, b in parent.items())
    assert length == price + sum(map(len, sel.values()))
    return dict(labels=labels, edges=edges, terminals=terminals, length=length,
                residual=residual, baseline=sum(len(set(c))-1 for c in cols))


def encodings(col):
    """Leave the column residual or replace it by factors of a state tree."""
    states = sorted(set(col))
    yield None
    for code in product(states, repeat=len(states)-2):
        degree = {a: code.count(a)+1 for a in states}
        tree = {a: set() for a in states}
        for b in code:
            a = min(x for x in states if degree[x] == 1)
            tree[a].add(b)
            tree[b].add(a)
            degree[a] -= 1
            degree[b] -= 1
        a, b = [x for x in states if degree[x] == 1]
        tree[a].add(b)
        tree[b].add(a)
        root = states[0]
        order = [root]
        branch = {}
        for v in order:
            for w in sorted(tree[v]):
                if w not in branch and w != root:
                    branch[w] = v
                    order.append(w)
        desc = {a: {a} for a in states}
        for v in reversed(order[1:]):
            desc[branch[v]].update(desc[v])
        yield {a: tuple(int(a in desc[v]) for v in order[1:]) for a in states}


def search(taxa):
    """Exponential in the description of the large-state tree choices."""
    cols = list(zip(*taxa, strict=True))
    high = {i: encodings(a) for i, a in enumerate(cols) if len(set(a)) > 3}
    winner = None
    for options in product(*high.values()):
        maps = dict(zip(high, options))
        rows = [[] for _ in taxa]
        decode = []
        for i, col in enumerate(cols):
            code = maps.get(i)
            first = len(rows[0])
            for a, row in zip(col, rows):
                row.extend(code[a] if code else [a])
            table = {bits: x for x, bits in code.items()} if code else None
            decode.append((first, len(rows[0]), table, col[0]))
        obj = solve(rows)
        labels = [[lookup.get(tuple(row[a:b]), default) if lookup else row[a]
                   for a, b, lookup, default in decode] for row in obj["labels"]]
        cost = sum(dist(labels[a], labels[b]) for a, b in obj["edges"])
        assert cost <= obj["length"]
        if winner is None or cost < winner["length"]:
            winner = dict(labels=labels, edges=obj["edges"], length=cost,
                          terminals=obj["terminals"], baseline=obj["baseline"])
    return winner


if __name__ == "__main__":
    method = search if sys.argv[1:] == ["--search"] else solve
    print(json.dumps(method(json.load(sys.stdin))))
