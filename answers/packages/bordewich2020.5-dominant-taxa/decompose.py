"""Split a dense positive triplet table into induced instances.

Input JSON: {"taxa": [...], "triplets": [[x,y,z], ...]} with [x,y,z]
meaning xy|z. Labels must be distinct integers. Output contains the local
tables, widths and an optimal network when the search succeeds.
"""

import argparse
import json
import sys
from functools import lru_cache
from itertools import combinations, permutations, product

from topology import decorate, paths, profile


def cell_key(a, b, c):
    return tuple(sorted((a, b, c)))


def read_table(taxa, triples):
    if (
        len(taxa) < 2
        or not all(type(x) is int for x in taxa)
        or len(set(taxa)) != len(taxa)
    ):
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
    """Scan each newly admitted pair once."""
    left = set(taxa) - {a, b}
    group = [a, b]
    i = 1
    while i < len(group) and left:
        for x in group[:i]:
            forced = {z for z in left if cells[cell_key(x, group[i], z)] != {z}}
            group.extend(sorted(forced))
            left -= forced
        i += 1
    return frozenset(group)


def representative(cells, block, taxa):
    # On (x,u,v) the outgroup x is represented by the candidate r.
    pairs = list(combinations(sorted(taxa - block), 2))
    for r in sorted(block):
        if all(
            all(
                (r if z == x else z) in cells[cell_key(r, u, v)]
                for z in cells[cell_key(x, u, v)]
            )
            for x in block
            for u, v in pairs
        ):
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
        factors.append(
            {
                "block": sorted(block),
                "parts": [sorted(c) for c in parts],
                "labels": labels,
                "triplets": triples,
            }
        )
    return factors


def construct_small(factors):
    """Construct an optimal binary network whenever every quotient has arity <= 3."""
    if any(len(f["parts"]) > 3 for f in factors):
        return None
    children = {}
    roots = {}
    label_of = {}

    def node(*kids):
        v = len(children)
        children[v] = list(kids)
        return v

    for x in factors[-1]["block"]:
        v = node()
        label_of[v] = x
        roots[(x,)] = v
    level = 0
    for f in factors:
        leaf = {i: roots[tuple(p)] for i, p in zip(f["labels"], f["parts"])}
        if len(leaf) == 2:
            top = node(*leaf.values())
        elif len(f["triplets"]) == 1:
            x, y, z = f["triplets"][0]
            top = node(node(leaf[x], leaf[y]), leaf[z])
        else:
            nres = len(f["triplets"])
            level = max(level, nres - 1)
            x = next(iter(set(leaf) - {t[2] for t in f["triplets"][:2]}))
            b, c = sorted(set(leaf) - {x})
            h = node(leaf[x])
            left, right = leaf[b], leaf[c]
            if nres == 3:
                extra = node(right)
                left, right = node(left, extra), extra
            top = node(node(left, h), node(right, h))
        roots[tuple(f["block"])] = top
    return {
        "root": top,
        "leaves": label_of,
        "arcs": [[u, v] for u, vs in children.items() for v in vs],
        "level": level,
    }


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
            factors.append(
                {
                    "block": sorted(y for part in parts for y in part),
                    "labels": labels,
                    "parts": parts,
                    "triplets": [list(t) for t in induced(cells, labels)],
                }
            )
    return factors


# In a local network on m ports, 0,...,m-1 are leaves. Each successive row
# gives the child indices of an internal vertex. The last row is the root.
def universal(m):
    # The first leaf belongs to the left side. Each other leaf chooses a side.
    rows = [(x,) for x in range(1, m)]

    def path(first, rest):
        v = first
        for x in rest:
            rows.append((v, x))
            v = m + len(rows) - 1
        return v

    left = path(0, range(m, 2 * m - 1))
    right = path(m, range(m + 1, 2 * m - 1))
    return tuple(rows + [(left, right)])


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
        ordinary = xs.difference(*[s for s in sets if len(s) > 1])
        chains = paths(cells, xs, ordinary)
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
            m = len(parts)
            if m == 2:
                rows = ((0, 1),)
            elif cap >= m - 1:
                rows = universal(m)
            else:
                projected = read_table(list(range(m)), wanted)
                local = [[owner[x] for x in chain] for chain in chains]
                rows = decorate(range(m), projected, local, cap)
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

                def side(order, rows=rows):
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


def construct(cells, factors, exact, cap=None):
    if all(len(f["labels"]) <= 3 for f in factors):
        result = construct_small(factors)
        return result if cap is None or result["level"] <= cap else None
    labels = factors[-1]["block"]
    leaves = dict(enumerate(labels))
    roots = {(x,): i for i, x in leaves.items()}
    arcs = []
    level = 0
    for f in factors:
        ports = {x: roots[tuple(part)] for x, part in zip(f["labels"], f["parts"])}

        def graft(plan, ports=ports):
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
            if cap == 0:
                return None
            k, plan = 1, level_one(cells, f["labels"])
            if plan is None:
                if cap is None and m > 4 and not exact:
                    return None
                for k in range(2, m if cap is None else min(cap + 1, m)):
                    plan = exact_plan(cells, f["labels"], k)
                    if plan is not None:
                        break
                if plan is None:
                    return None
        level = max(level, k)
        root = graft(plan)
        roots[tuple(f["block"])] = root
    return {
        "root": root,
        "leaves": leaves,
        "arcs": [e for group in arcs for e in group],
        "level": level,
    }


def analyze(taxa, triples, exact=False, cap=None):
    if cap is not None and (type(cap) is not int or cap < 0):
        raise ValueError("the level cap must be a nonnegative integer")
    cells = read_table(taxa, triples)
    factors = decompose(cells, taxa)
    local = adaptive(cells, taxa)
    for f in local:
        labels = f["labels"]
        proper = [
            s for s in sn_sets(cells, frozenset(labels)) if 1 < len(s) < len(labels)
        ]
        ordinary = frozenset(labels).difference(*proper)
        chains = paths(cells, labels, ordinary)
        f["exceptional_taxa"] = sorted(set(labels) - ordinary)
        f["chains"] = chains
        f["parameter"] = len(f["exceptional_taxa"]) + len(chains)
    witness = construct(cells, local, exact, cap)
    result = {
        "width": max(len(f["parts"]) for f in factors),
        "factors": factors,
        "adaptive_width": max(len(f["parts"]) for f in local),
        "adaptive_factors": local,
        "parameter": max(f["parameter"] for f in local),
        "optimal_network": witness,
    }
    if cap is not None:
        result.update(cap=cap, feasible=witness is not None)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument(
        "--exact",
        action="store_true",
        help="find the minimum level without a prescribed cap",
    )
    group.add_argument(
        "--cap",
        type=int,
        help="decide feasibility at this level and construct an optimum on success",
    )
    args = parser.parse_args()
    try:
        data = json.load(sys.stdin)
        output = analyze(data["taxa"], data["triplets"], args.exact, args.cap)
    except (KeyError, TypeError, ValueError) as error:
        parser.error(str(error))
    json.dump(output, sys.stdout, indent=2)
    print()
