"""Finite cluster search, hardwired LCA comparisons and witness construction."""
from itertools import combinations
import argparse
import json
from pathlib import Path

from restricted_realization import as_pair, prepare


CLASSES = ("normal", "level1", "galled", "vertex-galled")


def overlap(x, y):
    return bool((x & y) and (x & ~y) and (y & ~x))


def private(family):
    for a in family:
        choices = a
        for b in family:
            if overlap(a, b):
                choices &= ~b
        if not choices:
            return False
    return True


def level(family, galled):
    """Require closure under nonempty meets and the overlap conditions."""
    for a in family:
        core = None
        sides = []
        for b in family:
            if not overlap(a, b):
                continue
            meet = a & b
            if meet not in family or (core is not None and core != meet):
                return False
            if galled and any(overlap(b, c) for c in sides):
                return False
            core = meet
            sides.append(b)
    return True


def hasse(family):
    """Represent the covers by downward arcs and separate each hybrid vertex."""
    graph = {}
    ids = {}
    parents = {}
    new = -1
    for a in sorted(family):
        if a.bit_count() == 1:
            ids[a] = a.bit_length() - 1
        else:
            ids[a] = new
            new -= 1
        graph[ids[a]] = []
        above = [b for b in family if b != a and not (a & ~b)]
        parents[a] = sorted(b for b in above
                            if not any(c != b and not (c & ~b) for c in above))
    for a, covers in parents.items():
        child = ids[a]
        if len(covers) > 1:
            graph[new] = [child]
            child = new
            new -= 1
        for b in covers:
            graph[ids[b]].append(child)
    return graph


def disjoint_cycles(graph):
    """A fundamental cycle basis is vertex-disjoint exactly in this case."""
    parent = {}

    def ancestors(x):
        branch = [x]
        while x in parent:
            x = parent[x]
            branch.append(x)
        return branch

    used = set()
    for u, row in graph.items():
        for v in row:
            left, right = ancestors(u), ancestors(v)
            if left[-1] != right[-1]:
                # Reroot the first tree at u and attach it at v.
                for a, b in reversed(list(zip(left, left[1:]))):
                    parent[b] = a
                parent[u] = v
                continue
            while left and right and left[-1] == right[-1]:
                lca = left.pop()
                right.pop()
            vertices = {lca, *left, *right}
            if not used.isdisjoint(vertices):
                return False
            used.update(vertices)
    return True


def valid(family, kind):
    if kind == "normal":
        return private(family)
    if kind not in CLASSES:
        raise ValueError("unrecognized network class")
    return (level(family, kind != "level1") and
            (kind != "vertex-galled" or disjoint_cycles(hasse(family))))


def families(n, kind):
    """Enumerate certificates on small label sets. A set of labels is a bit mask."""
    full = (1 << n) - 1
    fixed = {full, *(1 << i for i in range(n))}
    optional = [a for a in range(1, full) if a not in fixed]
    for size in range(min(len(optional), n*n - len(fixed)) + 1):
        for chosen in combinations(optional, size):
            family = fixed.union(chosen)
            if valid(family, kind):
                yield family


def join(family, pair):
    a, b = pair
    x = (1 << a) | (1 << b)
    meet = max(family)
    for c in family:
        if not (x & ~c):
            meet &= c
    return meet if meet in family else None


def order(u, v, weak):
    return not (u & ~v) and (weak or u != v)


def accepts(family, rows, forbidden_mode):
    cache = {}

    def lookup(p):
        if p not in cache:
            cache[p] = join(family, p)
        return cache[p]

    for op, p, q in rows:
        u, v = lookup(p), lookup(q)
        if u is None or v is None:
            if op in ("lt", "eq") or forbidden_mode == "strict-lca":
                return False
        elif op == "eq":
            if u != v:
                return False
        elif op == "lt":
            if not order(u, v, False):
                return False
        elif order(u, v, op == "not_le"):
            return False
    return True


def solutions(n, required, forbidden, kind, *, forbidden_mode="strict", strict_required=False):
    rows = prepare(n, required, forbidden, forbidden_mode=forbidden_mode,
                   strict_required=strict_required)
    for family in families(n, kind):
        if accepts(family, rows, forbidden_mode):
            yield family


def profile_families(n, kind, pairs):
    """Generate representatives sufficient for every test on the indicated pairs."""
    if kind not in CLASSES:
        raise ValueError("unrecognized network class")
    active = {x for p in pairs for x in p}
    r = sum(a != b for a, b in pairs)
    keep = set(active)
    if kind == "normal":
        keep.update(sorted(set(range(n)) - active)[:2*r])
    if not keep:
        yield {(1 << n) - 1, *(1 << i for i in range(n))}
        return
    labels = sorted(keep)
    full = (1 << len(keep)) - 1
    fixed = {full, *(1 << i for i in range(len(keep)))}
    outside = {(1 << n) - 1, *(1 << i for i in range(n))}
    if kind == "vertex-galled":
        candidates = families(len(keep), kind)
    else:
        def generate():
            # Test the star before enumerating nonsingleton masks.
            yield fixed
            if not r:
                return
            size_bound = (2 if kind == "normal" else 1)*r
            optional = [a for a in range(1, full) if a not in fixed]
            for size in range(1, min(size_bound, len(optional)) + 1):
                for chosen in combinations(optional, size):
                    family = fixed.union(chosen)
                    if kind != "normal":
                        family.update(a & b for a, b in combinations(chosen, 2) if overlap(a, b))
                    if valid(family, kind):
                        yield family
        candidates = generate()
    for family in candidates:
        yield outside.union(sum(1 << x for i, x in enumerate(labels) if mask & (1 << i))
                            for mask in family)


def representatives(n, required, forbidden, kind, query=(), *,
                    forbidden_mode="strict", strict_required=False):
    rows = prepare(n, required, forbidden, forbidden_mode=forbidden_mode,
                   strict_required=strict_required)
    pairs = set(query) | {p for _, u, v in rows for p in (u, v)}
    for family in profile_families(n, kind, pairs):
        if accepts(family, rows, forbidden_mode):
            yield family


def realize(n, required, forbidden, kind, **options):
    family = next(representatives(n, required, forbidden, kind, **options), None)
    return None if family is None else hasse(family)


def forced(n, required, forbidden, kind, p, q, *, weak=True, conditional=False, **options):
    """Test order in every witness, requiring existence unless conditional=True."""
    p, q = as_pair(n, p), as_pair(n, q)
    feasible = False
    for family in representatives(n, required, forbidden, kind, (p, q), **options):
        feasible = True
        u, v = join(family, p), join(family, q)
        if u is None or v is None:
            if not conditional:
                return False
        elif not order(u, v, weak):
            return False
    if not feasible:
        raise ValueError("closure query requires a realizable input")
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=CLASSES)
    parser.add_argument("input", type=Path)
    parser.add_argument("--only-strict-required", action="store_true")
    args = parser.parse_args()
    request = json.loads(args.input.read_text())
    answer = realize(request["taxa"], request.get("required", ()), request.get("forbidden", ()),
                     args.kind, forbidden_mode=request.get("forbidden_mode", "strict"),
                     strict_required=args.only_strict_required)
    print(json.dumps({"realizable": answer is not None, "children": answer}))
