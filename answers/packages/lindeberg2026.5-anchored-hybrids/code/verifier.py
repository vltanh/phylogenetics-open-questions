"""Check finite LCA certificates using reachability and vertex deletions."""
import argparse
import json


def certificate_limit(n):
    m = n * n + n + 1
    h = m + m ** 4
    return (m + h) * (1 + h)


def positive_reach(vertices, edges):
    children = {x: set() for x in vertices}
    for x, y in edges:
        if x not in children or y not in children:
            raise ValueError("unknown endpoint")
        children[x].add(y)
    reach = {}
    for x in vertices:
        seen = set()
        todo = list(children[x])
        while todo:
            y = todo.pop()
            if y not in seen:
                seen.add(y)
                todo.extend(children[y])
        reach[x] = seen
    return reach


def costs(vertices, arcs):
    """Count globally defined hybrids and apply the common peer formula for level."""
    incoming = {x: set() for x in vertices}
    neighbors = {x: set() for x in vertices}
    for x, y in arcs:
        incoming[y].add(x)
        neighbors[x].add(y)
        neighbors[y].add(x)
    hybrids = {x for x in vertices if len(incoming[x]) > 1}
    peers = {x: set(vertices) for x in vertices}
    for removed in [set()] + [{x} for x in vertices]:
        remaining = set(vertices) - removed
        while remaining:
            todo = [remaining.pop()]
            for x in todo:
                for y in neighbors[x]:
                    if y in remaining:
                        remaining.remove(y)
                        todo.append(y)
            allowed = set(todo) | removed
            for x in todo:
                peers[x] &= allowed
    level = max((len(hybrids & peers[x] & peers[y])
                 for x in vertices for y in peers[x] if x != y), default=0)
    return len(hybrids), level


def normalize(relation, leaves):
    def label(p):
        if len(p) not in (1, 2) or not set(p) <= leaves.keys():
            raise ValueError("a label needs one or two known leaves")
        return frozenset(p)

    return {(label(p), label(q)) for p, q in relation}


def verify(vertices, arcs, leaves, relation, incomparable=(), *,
           network=False, per_block=False, k=None, bounded=True):
    """Check a certificate for the given input. The leaf map sends names to vertices."""
    vertices = set(vertices)
    arcs = {(x, y) for x, y in arcs}
    if not leaves or len(leaves) != len(set(leaves.values())):
        raise ValueError("use a nonempty injective leaf map")
    if bounded and len(vertices) > certificate_limit(len(leaves)):
        raise ValueError("certificate exceeds the polynomial bound")
    down = positive_reach(vertices, arcs)
    if any(v in down[v] for v in vertices):
        raise ValueError("directed cycle")
    if {v for v in vertices if not down[v]} != set(leaves.values()):
        raise ValueError("the named leaves must be exactly the sinks")
    for v in vertices:
        down[v].add(v)
    if network and not any(down[v] == vertices for v in vertices):
        raise ValueError("no common root")

    relation = normalize(relation, leaves)
    incomparable = normalize(incomparable, leaves)
    labels = {p for edge in relation | incomparable for p in edge}
    paths = positive_reach(labels, relation)
    lca = {}
    for p in labels:
        common = {v for v in vertices if all(leaves[x] in down[v] for x in p)}
        lowest = {v for v in common if all(v in down[w] for w in common)}
        if len(lowest) != 1:
            raise ValueError("missing or nonunique LCA")
        lca[p] = lowest.pop()
    for p, q in relation:
        if p in paths[q]:
            if lca[p] != lca[q]:
                raise ValueError("LCA equality violated")
        elif lca[p] == lca[q] or lca[p] not in down[lca[q]]:
            raise ValueError("strict LCA comparison violated")
    for p, q in incomparable:
        if lca[p] in down[lca[q]] or lca[q] in down[lca[p]]:
            raise ValueError("comparable LCAs")
    total, level = costs(vertices, arcs)
    if k is not None and (level if per_block else total) > k:
        raise ValueError("budget exceeded")
    return total, level


def parse_graph(data):
    def name(v):
        return tuple(v) if isinstance(v, list) else v

    def relation(key):
        return [(tuple(map(name, p)), tuple(map(name, q))) for p, q in data.get(key, [])]

    leaves = {name(v): name(v) for v in data["leaves"]}
    arcs = [(name(x), name(y)) for x, y in data["edges"]]
    vertices = {v for e in arcs for v in e} | set(leaves)
    return (vertices, arcs, leaves, relation("strict_lca_relation"),
            relation("incomparable_lca_relation"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=argparse.FileType("r"))
    parser.add_argument("--network", action="store_true")
    parser.add_argument("--per-block", action="store_true")
    parser.add_argument("--budget", type=int)
    args = parser.parse_args()
    with args.certificate:
        instance = parse_graph(json.load(args.certificate))
    total, level = verify(*instance, network=args.network, per_block=args.per_block, k=args.budget)
    print(json.dumps({"total": total, "level": level}, sort_keys=True))
