"""Compare the dynamic program with literal maps, routes and ancestor checks."""

from functools import cache
from itertools import combinations, product
from random import Random

from reconcile import Gene, Position, count_reconciliations


def oracle(vertices, arcs, gene, actual):
    """Enumerate complete maps and check all comparable gene-node pairs."""
    adjacent = {x: set() for x in vertices}
    for x, y in arcs:
        adjacent[x].add(y)

    @cache
    def paths(start, end):
        if start == end:
            return ((start,),)
        return tuple((start,) + p for w in adjacent[start] for p in paths(w, end))

    @cache
    def exits(start, end):
        return {x for p in paths(start, end) for x in p[1:] if x in adjacent[start]}

    nodes = {(): gene}
    pending = [()]
    for p in pending:
        for i, child in enumerate(nodes[p].children):
            q = p + (i,)
            pending.append(q)
            nodes[q] = child

    def tail(p):
        return p.identifier if p.kind == "vertex" else arcs[p.identifier][0]

    def head(p):
        return p.identifier if p.kind == "vertex" else arcs[p.identifier][1]

    placements = []
    ancestors = [(p[:i], p) for p in pending for i in range(len(p))]
    for p in pending:
        node = nodes[p]
        if node.event == "leaf":
            placements.append((Position("vertex", node.species),))
        elif node.event == "speciation":
            placements.append(tuple(Position("vertex", x) for x in vertices if len(adjacent[x]) >= 2))
        else:
            placements.append(tuple(Position("arc", e) for e in range(len(arcs))))

    def check(record):
        for u, v in ancestors:
            x, y = record[u], record[v]
            if x == y:
                if nodes[u].event != "duplication" or nodes[v].event != "duplication":
                    return False
            elif not paths(head(x), tail(y)):
                return False
        for p, node in nodes.items():
            if node.event == "speciation":
                start = record[p].identifier
                possible = [exits(start, head(record[p + (i,)])) for i in range(len(node.children))]
                if len(set().union(*possible)) < 2:
                    return False
        return True

    expected = sum(check(dict(zip(pending, placement))) for placement in product(*placements))
    assert actual.count == expected, (arcs, gene, actual, expected)
    if expected:
        assert actual.witness is not None and check(actual.witness)
        assert all(actual.witness[k] in vals for k, vals in zip(pending, placements))
    else:
        assert actual.witness is None


def small_genes(a, b):
    for first, second in product((Gene.speciation, Gene.duplication), repeat=2):
        yield first(a, b)
        yield first(a, a, b)
        yield first(second(a, b), a)
        yield first(second(a, a), b, a)
        yield first(second(a, b), second(a, a))


def main():
    a, b = Gene.leaf(3), Gene.leaf(4)
    vertices = tuple(range(5))
    genes = tuple(small_genes(a, b))
    possible = [e for e in combinations(vertices, 2) if e[0] < 3]
    checked = 0
    for active in product((False, True), repeat=len(possible)):
        host = tuple(e for e, include in zip(possible, active) if include)
        for gene in genes:
            actual = count_reconciliations(vertices, host, gene, witness=True)
            oracle(vertices, host, gene, actual)
            checked += 1

    rng = Random(2019)
    vertices = tuple(range(7))
    a, b = Gene.leaf(5), Gene.leaf(6)
    genes = tuple(small_genes(a, b))
    for _ in range(80):
        host = [(i, j) for i, j in combinations(vertices, 2)
                if i < 5 and rng.randrange(5) < 2]
        if host:
            host += rng.choices(host, k=rng.randrange(4))
        for gene in rng.sample(genes, 4):
            actual = count_reconciliations(vertices, host, gene, witness=True)
            oracle(vertices, host, gene, actual)
            checked += 1

    # A valid planted host whose two paths to taxon x diverge and reconverge.
    host = [("stem", "v"), ("v", "left"), ("v", "right"),
            ("left", "join"), ("right", "join"), ("join", "x"),
            ("left", "a"), ("right", "b"), ("right", "c")]
    vertices = tuple(dict.fromkeys(x for e in host for x in e))
    gene = Gene.speciation(Gene.leaf("x"), Gene.leaf("x"), Gene.leaf("x"))
    actual = count_reconciliations(vertices, host, gene, witness=True)
    oracle(vertices, host, gene, actual)
    assert actual.count == 1 and actual.witness[()] == Position("vertex", "v")
    checked += 1

    # Parallel arcs give distinct duplication placements, but a single
    # child vertex cannot separate the two paths at its parent.
    vertices = ("r", "a")
    host = [("r", "a"), ("r", "a")]
    a = Gene.leaf("a")
    spec = Gene.speciation(a, a)
    dup = Gene.duplication(a, a)
    assert count_reconciliations(vertices, host, spec).count == 0
    assert count_reconciliations(vertices, host, dup).count == 2
    for tree in (spec, dup):
        oracle(vertices, host, tree, count_reconciliations(vertices, host, tree, witness=True))
        checked += 1

    try:
        count_reconciliations((0, 1), [(0, 1), (1, 0)], Gene.leaf(0))
    except ValueError:
        pass
    else:
        raise AssertionError("cycle was accepted as a host DAG")
    print(f"{checked:,} brute-force map counts and returned witnesses agree, including reconvergence and parallel arcs.")


if __name__ == "__main__":
    main()
