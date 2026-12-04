"""Exhaustive legal subsets, independent graph closure, and synthetic local annealing."""

from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from local_joins import Join, LocalPoset, forest_joins, forest_obstructions
from local_joins import greedy_joins, local_anneal, try_join, try_merge


def reachability(size, arcs):
    relation = [[False] * size for _ in range(size)]
    for u, v in arcs:
        relation[u][v] = True
    for k in range(size):
        for i in range(size):
            if relation[i][k]:
                for j in range(size):
                    relation[i][j] |= relation[k][j]
    return relation


def valid(cols, arcs):
    relation = reachability(len(cols), arcs)
    return not any(relation[u][u] for u in range(len(cols))) and all(
        i < j for a, left in enumerate(cols) for b, right in enumerate(cols) if relation[a][b]
        for row, i in left for other, j in right if row == other
    )


def literal_batch(poset, candidates):
    old_and_new = list(poset.arcs)
    for join in candidates:
        arcs = old_and_new + [(b, a) for a, b in old_and_new]
        reached = reachability(len(poset.columns), arcs)
        if join.tail == join.head or reached[join.tail][join.head]:
            return False
        old_and_new.append((join.tail, join.head))
    return valid(poset.columns, old_and_new)


def sets(n):
    for size in range(n + 1):
        yield from combinations(range(n), size)


def check_forest(poset, joins):
    _, demands = forest_obstructions(poset, joins)
    solution = forest_joins(poset, joins)
    best = 0
    checks = 0
    for kept in sets(len(joins)):
        legal = literal_batch(poset, [joins[i] for i in kept])
        hitting = not any(set(path) <= set(kept) for path, _ in demands.values())
        assert legal == hitting
        if legal:
            best = max(best, sum(joins[i].weight for i in kept))
        checks += 1
    assert best == sum(joins[i].weight for i in solution.kept)
    assert literal_batch(poset, [joins[i] for i in solution.kept])
    admissible_paths = {path for path, _ in demands.values()}
    assert all(path in admissible_paths and amount >= 0 for path, amount in solution.path_packing)
    assert all(sum(flow for path, flow in solution.path_packing if i in path) <= join.weight
               for i, join in enumerate(joins))
    assert sum(joins[i].weight for i in solution.cut) == sum(flow for _, flow in solution.path_packing)
    return checks


def randomized():
    rng = Random(906)
    checks = moves = 0
    for _ in range(120):
        n = rng.randint(2, 7)
        sizes = [rng.randint(1, 3) for _ in range(n)]
        groups = []
        size = 0
        arcs = set()
        for k in sizes:
            group = list(range(size, size + k))
            groups.append(group)
            # Weakly connected order having incomparable entry and exit ports when k is 3.
            arcs.update((u, group[-1]) for u in group[:-1])
            size += k
        rows = [rng.randrange(4) for _ in range(size)]
        # A shuffle across components with preserved within-group index gives legal old arrows.
        available = [list(group) for group in groups]
        shuffled = []
        while any(available):
            selected = rng.choice([left for left in available if left])
            shuffled.append(selected.pop(0))
        position = {v: t for t, v in enumerate(shuffled)}
        cols = tuple(((row, position[u]),) for u, row in enumerate(rows))
        poset = LocalPoset(cols, frozenset(arcs))
        assert valid(cols, arcs)
        candidates = []
        for i in range(1, n):
            u = rng.choice(groups[i])
            v = rng.choice(groups[rng.randrange(i)])
            if rng.random() < 0.5:
                u, v = v, u
            if rng.random() < 0.85:
                candidates.append(Join(u, v, Q(rng.randrange(8), rng.randint(1, 4))))
        checks += check_forest(poset, candidates)

        for u, v in combinations(range(size), 2):
            for tail, head in ((u, v), (v, u)):
                candidate = Join(tail, head, Q(1))
                assert (try_join(poset, tail, head) is not None) == literal_batch(poset, [candidate])
                moves += 1
            rel = reachability(size, arcs)
            if rows[u] == rows[v] or rel[u][v] or rel[v][u]:
                assert try_merge(poset, u, v) is None
                moves += 1
                continue
            cols2 = list(cols)
            cols2[u] += cols2[v]
            cols2[v] = ()
            merged_arcs = {(u if a == v else a, u if b == v else b) for a, b in arcs}
            assert (try_merge(poset, u, v) is not None) == valid(cols2, merged_arcs)
            moves += 1
    print(f"{checks} candidate subsets and {moves} single-move decisions agreed with direct reachability.")


def star(n):
    cols = (((0, n),), ((1, 0),)) + tuple(((0, i),) for i in range(n))
    poset = LocalPoset(cols, frozenset())
    joins = [Join(0, 1, Q(2))] + [Join(1, 2 + i, Q(1)) for i in range(n)]
    exact = forest_joins(poset, joins)
    greedy, _ = greedy_joins(poset, joins)
    assert exact.kept == tuple(range(1, n + 1)) and greedy == (0,)
    print(f"Oriented star retains weight {n} optimally and 2 greedily.")


def synthetic_annealing():
    # In this supplied local order, the transit portal cannot get to the exit port.
    poset = LocalPoset((((0, 1),), ((1, 0),), ((2, 0),), ((3, 0),), ((0, 0),)),
                       frozenset({(1, 3), (2, 3)}))
    joins = (Join(0, 1, Q(1)), Join(2, 4, Q(1)))
    assert forest_joins(poset, joins).kept == (0, 1)
    assert check_forest(poset, joins) == 4

    # A middle homologous pair joins by AMA, then supported local order is added.
    initial = LocalPoset((((0, 0),), ((0, 1),), ((1, 0),), ((1, 1),)), frozenset())
    result = local_anneal(initial, {((0, 0), (1, 0)): Q(1)},
                          (((0, 0), (0, 1), Q(3)), ((1, 0), (1, 1), Q(2))))
    assert len(result.columns) == 3 and len(result.arcs) == 2
    assert ((0, 0), (1, 0)) in result.columns and valid(result.columns, result.arcs)
    print("Incomparable transit ports and full merge-then-join annealing checks passed.")


def sat_instance(n, clauses):
    cols = [((0, 0),)]  # Shared sink.
    arcs, leaf_groups = set(), []
    clause_cols = [None] * len(clauses)
    variable_cols = [None] * n
    row_of = {(c, v): 1 + i for i, (c, v) in enumerate(
        sorted({(c, abs(lit) - 1) for c, clause in enumerate(clauses) for lit in clause}))}

    def column(contents):
        idx = len(cols)
        if not contents:
            contents = ((1 + len(row_of) + idx, 0),)
        cols.append(tuple(contents))
        return idx

    for v in range(n):
        variable_cols[v] = column([(row, 0) for (_, x), row in row_of.items() if v == x])
    for c in range(len(clauses)):
        clause_cols[c] = column([(row, 1) for (d, _), row in row_of.items() if d == c])
    output = [(column(()), column(())) for _ in range(n)]
    for v in range(n):
        leaf_groups.append(tuple(Join(port, variable_cols[v], Q(1)) for port in output[v]))
        arcs.update((port, 0) for port in output[v])
    for c, clause in enumerate(clauses):
        group = []
        for literal in clause:
            u = column(())
            arcs.add((u, output[abs(literal) - 1][int(literal < 0)]))
            arcs.add((u, 0))
            group.append(Join(clause_cols[c], u, Q(1)))
        leaf_groups.append(tuple(group))
    return LocalPoset(tuple(cols), frozenset(arcs)), tuple(leaf_groups)


def check_hardness():
    rng = Random(76)
    formulas = [((1,), (-1,)), ((1, 2), (-1, 2), (-1, -2))]
    for _ in range(18):
        clauses = tuple(tuple(rng.choice((-1, 1)) * v for v in rng.sample((1, 2, 3), rng.randint(1, 3)))
                        for _ in range(rng.randint(2, 5)))
        formulas.append(clauses)
    assignments = tuple(product((False, True), repeat=3))
    witnessed = 0
    for clauses in formulas:
        state, groups = sat_instance(3, clauses)
        assert all(literal_batch(state, (j,)) for group in groups for j in group)
        for assignment in assignments:
            choices = [groups[v][int(assignment[v])] for v in range(3)]
            truth = all(any(assignment[abs(lit) - 1] == (lit > 0) for lit in clause) for clause in clauses)
            completion = any(literal_batch(state, (*choices, *suffix)) for suffix in product(*groups[3:]))
            assert truth == completion
            witnessed += 1
    print(f"{witnessed} fixed-assignment reduction cases checked against exhaustive literal choices.")


if __name__ == "__main__":
    randomized()
    star(50)
    synthetic_annealing()
    check_hardness()
