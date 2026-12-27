"""Split a dense positive triplet table into induced instances.

Input JSON: {"taxa": [...], "triplets": [[x,y,z], ...]} with [x,y,z]
meaning xy|z. Labels must be distinct integers. Output contains the local
tables, widths and an optimal network when the search succeeds.
"""
import argparse
from functools import lru_cache
from itertools import combinations, permutations, product
import json
import sys


def cell_key(a, b, c):
    return tuple(sorted((a, b, c)))


def read_table(taxa, triples):
    if len(taxa) < 2 or not all(type(x) is int for x in taxa) or len(set(taxa)) != len(taxa):
        raise ValueError("expected at least two distinct integer taxa")
    cells = {key: set() for key in combinations(sorted(taxa), 3)}
    for a, b, c in triples:
        if any(type(x) is not int for x in (a, b, c)):
            raise ValueError("expected integer observations")
        key = cell_key(a, b, c)
        if key not in cells:
            raise ValueError(f"invalid triple {key}")
        cells[key].add(c)
    if any(not value for value in cells.values()):
        raise ValueError("missing observation on a triple")
    return cells


def closure(cells, a, b, taxa):
    included = {a, b}
    while True:
        forced = {z for x, y in combinations(included, 2) for z in taxa - included
                  if cells[cell_key(x, y, z)] != {z}}
        if not forced:
            return frozenset(included)
        included.update(forced)


def representative(cells, block, taxa):
    # On (x,u,v) the outgroup x is represented by the candidate r.
    pairs = list(combinations(sorted(taxa - block), 2))
    for r in sorted(block):
        if all(all((r if z == x else z) in cells[cell_key(r, u, v)]
                   for z in cells[cell_key(x, u, v)])
               for x in block for u, v in pairs):
            return r
    return None


def decompose(cells, taxa):
    taxa = frozenset(taxa)
    subsets = sn_sets(cells, taxa)
    reps = {}
    for block in subsets:
        rep = representative(cells, block, taxa)
        if rep is not None:
            reps[block] = rep
    children = {block: [] for block in reps}
    for block in reps:
        if block != taxa:
            parent = min((other for other in reps if block < other), key=len)
            children[parent].append(block)
    factors = []
    for block in sorted(reps, key=lambda b: (len(b), sorted(b))):
        if len(block) == 1:
            continue
        parts = sorted(children[block], key=min)
        labels = [reps[c] for c in parts]
        triples = [list(t) for t in induced(cells, labels)]
        factors.append(dict(block=sorted(block), parts=[sorted(c) for c in parts],
                            labels=labels, triplets=triples))
    return factors


def construct_small(factors):
    """Construct an optimal binary network whenever every quotient has arity <= 3."""
    if any(len(f['parts']) > 3 for f in factors):
        return None
    children = {}
    roots = {}
    label_of = {}
    def node(*kids):
        v = len(children)
        children[v] = list(kids)
        return v
    for x in factors[-1]['block']:
        v = node()
        label_of[v] = x
        roots[(x,)] = v
    level = 0
    for f in factors:
        leaf = {i: roots[tuple(p)] for i, p in zip(f['labels'], f['parts'])}
        if len(leaf) == 2:
            top = node(*leaf.values())
        elif len(f['triplets']) == 1:
            x, y, z = f['triplets'][0]
            top = node(node(leaf[x], leaf[y]), leaf[z])
        else:
            nres = len(f['triplets'])
            level = max(level, nres - 1)
            x = next(iter(set(leaf) - {t[2] for t in f['triplets'][:2]}))
            b, c = sorted(set(leaf) - {x})
            h = node(leaf[x])
            left, right = leaf[b], leaf[c]
            if nres == 3:
                extra = node(right)
                left, right = node(left, extra), extra
            top = node(node(left, h), node(right, h))
        roots[tuple(f['block'])] = top
    return dict(root=top, leaves=label_of, arcs=[[u, v] for u, vs in children.items() for v in vs],
                level=level)


def induced(cells, labels):
    for key in combinations(sorted(labels), 3):
        for z in sorted(cells[key]):
            x, y = [t for t in key if t != z]
            yield (x, y, z)


def sn_sets(cells, taxa):
    sets = {frozenset([x]) for x in taxa}
    sets.update(closure(cells, a, b, taxa) for a, b in combinations(sorted(taxa), 2))
    return sorted(sets, key=lambda block: (-len(block), sorted(block)))


def adaptive(cells, taxa):
    """Recompute representatives on each restriction. Emit factors in graft order."""
    factors = []
    stack = [{x: [x] for x in taxa}]
    while stack:
        leaves = stack.pop()
        current = frozenset(leaves)
        for block in sn_sets(cells, current):
            if 1 < len(block) < len(current):
                r = representative(cells, block, current)
                if r is not None:
                    low = {x: leaves[x] for x in block}
                    high = {x: leaves[x] for x in current - block}
                    high[r] = sorted(y for part in low.values() for y in part)
                    stack.extend([high, low])
                    break
        else:
            labels = sorted(current)
            parts = [leaves[x] for x in labels]
            factors.append(dict(block=sorted(y for part in parts for y in part),
                                labels=labels, parts=parts,
                                triplets=[list(t) for t in induced(cells, labels)]))
    return factors


# In a local network on m ports, 0,...,m-1 are leaves. Each successive row
# gives the child indices of an internal vertex. The last row is the root.
def profile(m, rows):
    parents = {m+i: [] for i, row in enumerate(rows) if len(row) == 1}
    for u, row in enumerate(rows, m):
        for x in row:
            if x in parents:
                parents[x].append(u)
    clusters = set()
    for selection in product(*parents.values()):
        keep = dict(zip(parents, selection))
        below = [1 << i for i in range(m)]
        for u, row in enumerate(rows, m):
            below.append(sum(below[x] for x in row if keep.get(x, u) == u))
        clusters.update(below[m:])
    result = set()
    for mask in clusters:
        inside = [x for x in range(m) if (mask >> x) & 1]
        outside = set(range(m)) - set(inside)
        result.update((a, b, c) for a, b in combinations(inside, 2) for c in outside)
    return frozenset(result)


def universal(m):
    # The first leaf belongs to the left side. Each other leaf chooses a side.
    rows = [(x,) for x in range(1, m)]
    def path(first, rest):
        v = first
        for x in rest:
            rows.append((v, x))
            v = m + len(rows) - 1
        return v
    left = path(0, range(m, 2*m-1))
    right = path(m, range(m+1, 2*m-1))
    return tuple(rows + [(left, right)])


def networks(m, r):
    """All labelled binary networks on m ports with exactly r reticulations."""
    def visit(slots, rows, left):
        if len(slots) == 1 and left == 0:
            yield rows
            return
        v = m + len(rows)
        for a, b in combinations(sorted(set(slots)), 2):
            next_slots = list(slots)
            next_slots.remove(a)
            next_slots.remove(b)
            yield from visit(next_slots + [v], rows + ((a, b),), left)
        if left:
            for a in sorted(set(slots)):
                next_slots = list(slots)
                next_slots.remove(a)
                yield from visit(next_slots + [v, v], rows + ((a,),), left-1)
    yield from visit(list(range(m)), (), r)


@lru_cache(None)
def tiny(m, r):
    by_profile = {}
    for rows in networks(m, r):
        by_profile.setdefault(profile(m, rows), rows)
    return sorted(by_profile.items(), key=lambda pair: -len(pair[0]))


def top_network(m, wanted, k):
    if m == 2:
        return ((0, 1),)
    if k >= m-1:
        return universal(m)
    for r in range(k+1):
        if m <= 4:
            for seen, rows in tiny(m, r):
                if wanted <= seen:
                    return rows
        else:
            for rows in networks(m, r):
                if wanted <= profile(m, rows):
                    return rows
    return None


def cuts(sets, todo):
    """Enumerate partitions into SN-sets without permuting the parts."""
    if not todo:
        yield ()
        return
    a = min(todo)
    for part in sets:
        if a in part and part <= todo:
            for rest in cuts(sets, todo - part):
                yield (part,) + rest


def exact_plan(cells, labels, cap):
    """Dynamic program over the partitions below the highest cut-arcs."""
    @lru_cache(None)
    def solve(xs):
        if len(xs) == 1:
            return next(iter(xs))
        sets = [s for s in sn_sets(cells, xs) if s != xs]
        for parts in cuts(sets, xs):
            sub = [solve(s) for s in parts]
            if any(p is None for p in sub):
                continue
            owner = {x: i for i, s in enumerate(parts) for x in s}
            wanted = set()
            for a, b, c in induced(cells, xs):
                u, v, w = owner[a], owner[b], owner[c]
                if len({u, v, w}) == 3:
                    wanted.add((min(u, v), max(u, v), w))
            rows = top_network(len(parts), wanted, cap)
            if rows is not None:
                return sub, rows
        return None
    return solve(frozenset(labels))


def fork(cells, xs):
    """Recover a dense tree's root split by the graph of paired taxa."""
    adj = {x: set() for x in xs}
    for a, b, _ in induced(cells, xs):
        adj[a].add(b)
        adj[b].add(a)
    stack = [min(xs)]
    seen = set(stack)
    while stack:
        for x in adj[stack.pop()] - seen:
            stack.append(x)
            seen.add(x)
    return seen, set(xs) - seen


def arm(cells, xs):
    order = []
    while len(xs) > 2:
        a, b = fork(cells, xs)
        if len(b) == 1:
            a, b = b, a
        if len(a) != 1:
            return []
        order.append(min(a))
        xs = b
    return [order + list(end) for end in permutations(sorted(xs))]


def one_gall(cells, labels):
    """Search for a single cycle with every ordinary leaf directly on an arm."""
    labels = sorted(labels)
    m = len(labels)
    pos = {x: i for i, x in enumerate(labels)}
    wanted = {(pos[a], pos[b], pos[c]) for a, b, c in induced(cells, labels)}
    for r in labels:
        ordinary = set(labels) - {r}
        a, b = fork(cells, ordinary)
        splits = [(ordinary, set())]
        if b:
            splits.append((a, b))
        for left, right in splits:
            for first, second in product(arm(cells, left), arm(cells, right)):
                rows = [(pos[r],)]
                def side(order):
                    v = m
                    for x in reversed(order):
                        rows.append((pos[x], v))
                        v = m + len(rows) - 1
                    return v
                rows.append((side(first), side(second)))
                if wanted <= profile(m, rows):
                    return list(labels), rows
    return None


def level_one(cells, labels):
    """Build the maximal SN-set hierarchy and test its union tables."""
    sets = sn_sets(cells, frozenset(labels))
    plan = {}
    for group in reversed(sets):
        if len(group) == 1:
            plan[group] = min(group)
            continue
        parts = []
        covered = set()
        for s in sets:
            if s < group and not (s & covered):
                parts.append(s)
                covered.update(s)
        if len(parts) == 2:
            rows = [(0, 1)]
        else:
            owner = {x: i for i, s in enumerate(parts) for x in s}
            local = {}
            for a, b, c in induced(cells, group):
                t = cell_key(owner[a], owner[b], owner[c])
                if len(set(t)) == 3:
                    local.setdefault(t, set()).add(owner[c])
            cycle = one_gall(local, range(len(parts)))
            if cycle is None:
                return None
            rows = cycle[1]
        plan[group] = [plan[s] for s in parts], rows
    return plan[frozenset(labels)]


def construct(cells, factors, exact):
    if all(len(f['labels']) <= 3 for f in factors):
        return construct_small(factors)
    labels = factors[-1]['block']
    leaves = dict(enumerate(labels))
    roots = {(x,): i for i, x in leaves.items()}
    arcs = []
    level = 0
    for f in factors:
        ports = {x: roots[tuple(part)] for x, part in zip(f['labels'], f['parts'])}
        def graft(plan):
            if isinstance(plan, int):
                return ports[plan]
            children, rows = plan
            nodes = [graft(c) for c in children]
            for row in rows:
                u = len(leaves) + len(arcs)
                arcs.append([[u, nodes[v]] for v in row])
                nodes.append(u)
            return nodes[-1]
        # An irreducible table of order above two cannot be a tree.
        m = len(ports)
        if m == 2:
            k, plan = 0, (list(ports), [(0, 1)])
        else:
            k, plan = 1, level_one(cells, f['labels'])
            if plan is None:
                if m > 4 and not exact:
                    return None
                for k in range(2, m):
                    plan = exact_plan(cells, f['labels'], k)
                    if plan is not None:
                        break
                assert plan is not None
        level = max(level, k)
        root = graft(plan)
        roots[tuple(f['block'])] = root
    return dict(root=root, leaves=leaves, arcs=[e for group in arcs for e in group],
                level=level)


def analyze(taxa, triples, exact=False):
    cells = read_table(taxa, triples)
    factors = decompose(cells, taxa)
    local = adaptive(cells, taxa)
    return dict(width=max(len(f['parts']) for f in factors), factors=factors,
                adaptive_width=max(len(f['parts']) for f in local), adaptive_factors=local,
                optimal_network=construct(cells, local, exact))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exact', action='store_true',
                        help='permit exponential search on unresolved factors of order above four')
    args = parser.parse_args()
    data = json.load(sys.stdin)
    json.dump(analyze(data['taxa'], data['triplets'], args.exact),
              sys.stdout, indent=2)
    print()
