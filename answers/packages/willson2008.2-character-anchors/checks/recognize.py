"""Screen binary character tables and decide forced hybrid parent triples."""

from argparse import ArgumentParser
from itertools import combinations
import json
import sys


def supports(genomes):
    out = {}
    for x, state in genomes.items():
        for site in state:
            out.setdefault(site, set()).add(x)
    return {site: frozenset(rows) for site, rows in out.items()}


def screen(genomes):
    """Conclusions require compatibility with A1 to A4. Activity is a separate promise."""
    mutations = {v: set(row) for v, row in genomes.items()}
    cols = supports(mutations)
    patterns = set(cols.values())
    crossing = [(a, b) for a, b in combinations(patterns, 2) if a & b and a - b and b - a]
    isolated, active = [], []
    if len(crossing) == 1:
        a, b = crossing[0]
        if len(a) == len(b) == 2 and not any(frozenset([p]) in patterns for p in a | b):
            isolated.append([next(iter(a & b)), *sorted(a ^ b)])
    for x in sorted(mutations):
        inherited = {i for i in mutations[x] if len(cols[i]) > 1}
        labels = [p for p in sorted(mutations) if p != x and frozenset([x, p]) in patterns]
        for p, q in combinations(labels, 2):
            if inherited == mutations[p] | mutations[q]:
                active.append([x, p, q])
    return {
        "hybrid_exists_if_compatible": bool(crossing),
        "forced_if_compatible": isolated,
        "terminal_if_compatible_and_active": active,
    }


def decorate(rows, order, parents):
    """Recover the unique decoration of a given graph or return None.

    Rows are indexed by sampled vertices. The graph must have a topological order
    beginning with the sampled root. The caller supplies all vertices in parents.
    """
    if not order:
        return None
    root = order[0]
    if root not in rows or rows[root] or parents[root] or len(set(order)) != len(order):
        return None
    if set(parents) != set(order) or not set(rows) <= set(order):
        return None
    children = {v: [] for v in order}
    ancestors = {}
    for v in order:
        ps = set(parents[v])
        if len(ps) != len(parents[v]):
            return None
        if (not ps and v != root) or len(ps) > 2 or not ps <= ancestors.keys():
            return None
        if any(p in ancestors[q] or q in ancestors[p] for p, q in combinations(ps, 2)):
            return None
        ancestors[v] = {v}.union(*(ancestors[p] for p in ps))
        for p in ps:
            children[p].append(v)
    visible = {}
    for v in reversed(order):
        if v not in rows and len(children[v]) < 2:
            return None
        visible[v] = {v} if v in rows else set()
        for w in children[v]:
            if len(parents[w]) == 1:
                visible[v].update(visible[w])
        if not visible[v]:
            return None

    origin = {v: set() for v in order}
    mutated = {v: set() for v in order}
    for site, carriers in supports(rows).items():
        common = set.intersection(*(ancestors[v] for v in carriers))
        u = next(v for v in reversed(order) if v in common)
        if not common <= ancestors[u] or u == root:
            return None
        origin[u].add(site)
        for v in order:
            if u in ancestors[v] and visible[v] & carriers:
                mutated[v].add(site)

    if any(set(rows[v]) != mutated[v] for v in rows):
        return None
    for v in order[1:]:
        ps = tuple(parents[v])
        if len(ps) == 1:
            if not origin[v] or mutated[v] != mutated[ps[0]] | origin[v]:
                return None
        else:
            p, q = ps
            if not origin[p] | origin[q] <= mutated[v]:
                return None
            if mutated[v] != origin[v] | (mutated[v] & (mutated[p] | mutated[q])):
                return None
    return mutated, origin


def explanations(genomes, root):
    """Generate witnesses up to hidden vertex renaming. Duplicate witnesses are harmless."""
    if root not in genomes:
        raise ValueError("root must be sampled")
    if genomes[root]:
        return
    labels = [root] + sorted(set(genomes) - {root})
    k = len(labels)
    rows = {v: set(genomes[x]) for v, x in enumerate(labels)}
    patterns = set(supports(rows).values())
    laminar = not any(a & b and a - b and b - a for a, b in combinations(patterns, 2))
    s = len(patterns)
    capacity = 0 if laminar else max(0, k - 3)
    limit = min(k + max(0, k - 2) + capacity, 1 + capacity + s)
    order, parents, depth = [0], {0: ()}, {0: 0}
    ancestors, children = {0: {0}}, {0: 0}

    def visit(n, next_hidden, normals, need_normal):
        remaining = n - len(order)
        if len(need_normal) > min(s - normals, remaining):
            return
        if any(children[v] + remaining < 2 for v in range(k, next_hidden)):
            return
        if remaining == 0:
            decoration = decorate(rows, order, parents)
            if decoration is not None:
                mutated, origin = decoration
                yield {
                    "labels": {x: i for i, x in enumerate(labels)},
                    "order": list(order),
                    "parents": [sorted(parents[i]) for i in range(n)],
                    "genomes": [sorted(mutated[i]) for i in range(n)],
                    "origins": [sorted(origin[i]) for i in range(n)],
                }
            return
        # Order by longest-path depth, breaking ties by index. Hidden vertices
        # can always be named consecutively in order of first appearance.
        last = order[-1]
        for v in range(1, min(n, next_hidden + 1)):
            if v in parents or (v >= k and remaining < 3):
                continue
            for size in (1, 2):
                if size == 1 and normals == s:
                    continue
                if size == 2 and len(order) - 1 - normals >= capacity:
                    continue
                for ps in combinations(order, size):
                    p = ps[-1]
                    if size == 2 and ps[0] in ancestors[p]:
                        continue
                    d = depth[p] + 1
                    if (d, v) <= (depth[last], last):
                        continue
                    if size == 1 and v < k and p < k and not rows[p] < rows[v]:
                        continue
                    depth[v], parents[v], children[v] = d, ps, 0
                    ancestors[v] = {v}.union(*(ancestors[u] for u in ps))
                    order.append(v)
                    for u in ps:
                        children[u] += 1
                    wanted = need_normal - {p} if size == 1 else need_normal
                    if v >= k:
                        wanted = wanted | {v}
                    yield from visit(n, next_hidden + (v >= k), normals + (size == 1), wanted)
                    for u in ps:
                        children[u] -= 1
                    order.pop()
                    del parents[v], children[v], depth[v], ancestors[v]

    for n in range(k, limit + 1):
        yield from visit(n, k, 0, set())


def exact(genomes, root, target, p, q):
    if len({target, p, q}) != 3 or not {target, p, q} <= set(genomes):
        raise ValueError("target, p and q must be distinct sampled labels")
    witnesses = {}
    for witness in explanations(genomes, root):
        label = witness["labels"]
        present = set(witness["parents"][label[target]]) == {label[p], label[q]}
        witnesses.setdefault("with" if present else "without", witness)
        if len(witnesses) == 2:
            break
    kind = {
        frozenset(): "incompatible",
        frozenset(["with"]): "forced",
        frozenset(["without"]): "excluded",
        frozenset(["with", "without"]): "ambiguous",
    }[frozenset(witnesses)]
    return {"status": kind, "witnesses": witnesses}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--exact", action="store_true", help="search all A1 to A4 explanations")
    parser.add_argument("input", nargs="?", help="JSON input, default standard input")
    args = parser.parse_args()
    if args.input is None:
        data = json.load(sys.stdin)
    else:
        with open(args.input, encoding="utf-8") as stream:
            data = json.load(stream)
    result = exact(**data) if args.exact else screen(data["genomes"])
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
