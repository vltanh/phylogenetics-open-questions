"""Independent graph, optimization and reduction checks."""
from itertools import combinations, product
from random import Random

from grammar import domain, enumerate_terms, labels, relabel
from graphs import key
from reduction import build, disjunction
from solve import check, completions, cut_bill, optimum
from mincut import greedy, minimum_cut


def project(tree, xs):
    return relabel(tree, {x: x for x in xs})


def tables():
    taxa = frozenset(range(4))
    triples = list(combinations(taxa, 3))
    alphabet = {s: enumerate_terms("N", frozenset(s)) for s in triples}
    assert all(len(ts) == len({key(t, s) for t in ts}) == 61 for s, ts in alphabet.items())
    assert [len(domain(s)) for s in "NFULS"] == [3, 6, 6, 8, 9]
    nets = enumerate_terms("N", taxa)
    out = []
    for tree in nets:
        table = tuple(project(tree, s) for s in triples)
        for s, t in zip(triples, table):
            assert t in alphabet[s] and key(tree, s) == key(t, s)
        out.append(table)
    assert len(set(out)) == len(nets)
    return taxa, nets, out


def check_solver(taxa, nets, out):
    def trial(data):
        losses = [sum(w for t, w in data if t not in row) for row in out]
        low = min(losses)
        winners = {n for n, v in zip(nets, losses) if v == low}
        rows = check(taxa, data)
        bill, left = minimum_cut(taxa, rows)
        assert bill == cut_bill(rows, taxa, left) == min(
            cut_bill(rows, taxa, frozenset(c)) for j in range(1, len(taxa))
            for c in combinations(taxa, j))
        witness = greedy(taxa, data)
        assert witness in nets
        for mode in (True, False):
            cost, count, examples = optimum(taxa, data, cuts=mode)
            assert cost == low and count == len(winners)
            assert len(set(examples)) == min(2, count) and set(examples) <= winners

    r = Random(816)
    trial([])
    for _ in range(18):
        row = r.choice(out)
        trial([(t, 1) for t in row])
        trial([(r.choice(r.choice(out)), r.randrange(9)) for _ in range(12)])
        trial([(t, 1 << 90) for t in row[:2]] + [(r.choice(row), 0)])
    def binary_tree(t):
        return t[0] == "t" or (len(t[1]) == 2 and all(
            u[0] == "b" and binary_tree(u[1]) for u in t[1]))

    for tree, row in zip(nets, out):
        if binary_tree(tree):
            assert greedy(taxa, [(t, 1) for t in row]) == tree
    a, b = enumerate_terms("N", frozenset(range(3)))[:2]
    assert completions(taxa, [a, a, b]) == (0, ())
    larger = frozenset(range(5))
    nets5 = enumerate_terms("N", larger)
    assert completions(larger, [])[0] == len(nets5)
    for t in r.sample(nets5, 5):
        row = [project(t, s) for s in combinations(larger, 3)]
        assert completions(larger, row) == (1, (t,))
        assert all(key(t, labels(u)) == key(u, labels(u)) for u in row)


def check_reduction():
    instances = [(1, []), (1, [(1, 1, 1)]), (2, [(2, -2, 2)]),
                 (3, [(2, 3, -1)]), (4, disjunction(2, -3, 4))]
    for n, clauses in instances:
        reports, realize = build(n, clauses)
        cells = [frozenset(labels(t)) for t in reports]
        assert len(set(cells)) == len(cells)
        ground = frozenset.union(*cells)
        assert all(any(set(p) <= s for s in cells) for p in combinations(ground, 2))
        seen = set()
        for bits in product((False, True), repeat=n-1):
            values = (False,) + bits
            sat = all(len({values[abs(i)-1] ^ (i < 0) for i in c}) == 2 for c in clauses)
            if n == 4:
                assert sat == (values[3] == (values[1] or not values[2]))
            tree = realize(values)
            assert sat == (tree is not None)
            if sat:
                assert tree not in seen
                seen.add(tree)
                for t, cell in zip(reports, cells):
                    assert project(tree, cell) == t
                    assert key(tree, cell) == key(t, cell)


if __name__ == "__main__":
    check_solver(*tables())
    check_reduction()
    print("Graph restrictions, optimum multiplicities and circuit witnesses passed.")
