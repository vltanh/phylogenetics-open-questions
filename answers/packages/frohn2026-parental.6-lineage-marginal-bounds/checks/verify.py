"""Cross-check local bounds, exact cached messages and native branch optima."""

from copy import deepcopy
from itertools import product
from math import inf, isclose
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from instances import Network, alternating_spine, normal_spines, spine_order, stacked_galls, wide_exits
from lineage_bounds import CachedJunction, Problem, ScopeTree, factor_bound, projected_bounds
from native_models import incoming, pps


def check_solution(problem, junction, expected, pins):
    assert isclose(junction.value, expected, abs_tol=1e-8)
    lineage = junction.labeling()
    if expected == inf:
        assert lineage is None
        return
    assert all(lineage[v] in allowed for v, allowed in enumerate(problem.domain))
    assert all(bool(lineage[v] & problem.bits[s]) == wanted for v, s, wanted in pins)
    assert sum(term.local(tuple(lineage[v] for v in term.scope))
               for term in problem.factor) == round(expected)


def exact(graph, alphabet, repetitions):
    problem = Problem(graph, alphabet)
    base = factor_bound(problem)
    junction = CachedJunction(problem)
    native = pps(graph, alphabet)
    opt = native.solve(True)
    lp = native.solve(False)
    assert lp <= base+1e-8 <= opt+2e-8
    assert isclose(opt, junction.value, abs_tol=1e-8)
    assert isclose(junction.lp_value(), opt, abs_tol=1e-8)
    check_solution(problem, junction, opt, [])
    branch = Random(104 + len(graph.labels))
    vertices = [v for v, label in enumerate(graph.labels) if label is None]
    pins = {}
    entries = len(junction.decomposition.order)
    touched = 0
    compare_count = 0
    for _ in range(repetitions):
        v = branch.choice(vertices)
        s = branch.choice(alphabet)
        required = branch.choice([False, True, None])
        if required is None:
            pins.pop((v, s), None)
        else:
            pins[v, s] = required
        score = junction.pin(v, s, required)
        fresh = pps(graph, alphabet)
        fresh.equalities.extend(({("a", u, a): 1}, int(include))
                                for (u, a), include in pins.items())
        reference = fresh.solve(True)
        assert isclose(score, reference, abs_tol=1e-8)
        entries_after = 1
        at = v
        while (at := junction.decomposition.parent[at]) is not None:
            entries_after += 1
        assert junction.last_touched == entries_after <= entries
        touched += entries_after
        current = [(u, a, include) for (u, a), include in pins.items()]
        check_solution(problem, junction, reference, current)
        if compare_count < 2 or required is None:
            stronger = factor_bound(problem, current)
            bag_lp = junction.lp_value()
            assert bag_lp == reference or isclose(bag_lp, reference, abs_tol=1e-8)
            native_after = pps(graph, alphabet)
            native_after.equalities.extend(({("a", u, a): 1}, int(include))
                                          for (u, a), include in pins.items())
            assert native_after.solve(False) <= stronger+1e-8 <= reference+2e-8
            compare_count += 1
    return touched, compare_count, entries * repetitions, lp, base, opt


def check_branch_scores(cache, pins):
    """Compare each additional pin against a separately solved native model."""
    problem = cache.problem
    unchanged = deepcopy((cache.condition, cache.message, cache.witness, cache.last_touched))
    scores = cache.branch_scores()
    assert unchanged == (cache.condition, cache.message, cache.witness, cache.last_touched)
    indicators = {(v, s) for v, label in enumerate(problem.graph.labels) if label is None
                  for s in problem.bits}
    assert scores.keys() == indicators
    for (v, s), alternatives in scores.items():
        assert min(alternatives) == cache.value
        for include, value in enumerate(alternatives):
            model = pps(problem.graph, tuple(problem.bits))
            model.equalities.extend(({("a", u, t): 1}, int(b))
                                    for u, t, b in [*pins, (v, s, include)])
            assert isclose(model.solve(True), value, abs_tol=1e-8)


def check_rows(cache, pins):
    """Enumerate nonempty sets directly, without path-count pruning."""
    problem = cache.problem
    graph = problem.graph
    parents = incoming(graph)
    masks = range(1, 1 << len(problem.bits))
    domains = [masks if label is None else [problem.bits[label]] for label in graph.labels]
    costs = [{row: inf for row in rows} for rows in cache.rows]
    for states in product(*domains):
        if states[graph.root].bit_count() != 1:
            continue
        if any(bool(states[v] & problem.bits[s]) != b for v, s, b in pins):
            continue
        cost = 0
        for v, incoming_nodes in enumerate(parents):
            if v == graph.root:
                continue
            inherited, capacity = 0, 0
            for u in incoming_nodes:
                inherited |= states[u]
                capacity += states[u].bit_count()
            if states[v].bit_count() > capacity:
                break
            cost += (states[v] & ~inherited).bit_count()
        else:
            for v, bag in enumerate(cache.decomposition.bag):
                row = tuple(states[u] for u in bag)
                costs[v][row] = min(costs[v][row], cost)
    expected = tuple(tuple(table[row] for row in rows)
                     for table, rows in zip(costs, cache.rows, strict=True))
    assert cache.conditional_rows() == expected
    assert all(min(table) == cache.value for table in expected)


def check_sweeps():
    check_rows(CachedJunction(Problem(Network([1], []), (0, 1))), [])
    for graph, alphabet in ((alternating_spine(2).graph, (0, 1)),
                            (stacked_galls(2).graph, (0, 1)),
                            (stacked_galls(1, diamond=True).graph, (0, 1, 2))):
        problem = Problem(graph, alphabet)
        order = list(range(len(graph.labels)))
        Random(54321).shuffle(order)
        for permutation in (None, order):
            cache = CachedJunction(problem, permutation)
            pins = {}
            for state, b in ((0, None), (0, True), (1, True), (0, None), (1, None)):
                cache.pin(graph.root, state, b)
                if b is None:
                    pins.pop(state, None)
                else:
                    pins[state] = b
                active = [(graph.root, s, bit) for s, bit in pins.items()]
                check_rows(cache, active)
                check_branch_scores(cache, active)
                assert isclose(cache.value, cache.lp_value(), abs_tol=1e-8)
    for invalid in ((), (0,), (0, 0, 1, 2), (-1, 1)):
        try:
            CachedJunction(problem, invalid)
        except ValueError:
            continue
        raise AssertionError("accepted invalid order")


def segment_table():
    """Exact transition matrix for the normal-spine segment in the paper."""
    triples = tuple(product((0, 1), repeat=3))
    matrix = []
    for initial in triples:
        row = {initial: 0}
        for a, b in ((0, 1), (0, 2), (1, 2)):
            for target in (0, 1):
                new = {}
                for previous, cost in row.items():
                    for u, v in product((0, 1), repeat=2):
                        current = list(previous)
                        current[a], current[b] = u, v
                        key = tuple(current)
                        val = cost + (previous[a] != u) + (previous[b] != v) + (u == v != target)
                        new[key] = min(new.get(key, inf), val)
                row = new
        matrix.append(tuple(row[q] for q in triples))
    assert all(min(row) >= 1 and row[0] >= 3 for row in matrix)
    assert min(matrix[0]) == min(matrix[-1]) == 2


def check_network(graph):
    children = [[] for _ in graph.labels]
    degrees = [0]*len(graph.labels)
    for u, v in graph.edges:
        children[u].append(v)
        degrees[v] += 1
    for v, nodes in enumerate(children):
        assert len(set(nodes)) == len(nodes)
        if v == graph.root:
            assert (degrees[v], len(nodes)) == (0, 2)
        elif nodes:
            assert (degrees[v], len(nodes)) in {(1, 2), (2, 1)}
        else:
            assert degrees[v] == 1
        if nodes:
            assert any(degrees[u] == 1 for u in nodes)


def check_relaxation():
    # Exhaustive prescriptions on a small factor tree, with disconnected
    # occurrences of a hybrid parent, also exercise changes of the tie rule.
    for graph in (stacked_galls(1, diamond=True).graph, alternating_spine(2).graph,
                  normal_spines(1).graph):
        problem = Problem(graph, [0, 1])
        for reverse in (False, True):
            tree = ScopeTree(problem, reverse_ties=reverse)
            assert tree.decomposition.width <= 2
            pins = {}
            for state, flag in ((0, None), (1, False), (0, False), (0, True), (1, None)):
                tree.pin(graph.root, state, flag)
                if flag is None:
                    pins.pop(state, None)
                else:
                    pins[state] = flag
                current = [(graph.root, s, b) for s, b in pins.items()]
                assert tree.value <= factor_bound(problem, current)+1e-8
                for (v, s), trials in tree.branch_scores().items():
                    assert min(trials) == tree.value
                    for b, lower in enumerate(trials):
                        pin = (v, s, bool(b))
                        candidate = pps(graph, [0, 1])
                        candidate.equalities.extend(
                            ({("a", u, t): 1}, int(f)) for u, t, f in current+[pin])
                        assert lower <= candidate.solve(True)+1e-8
                        if len(graph.labels) < 12:
                            assert lower <= factor_bound(problem, current+[pin])+1e-8
                            independent = ScopeTree(problem, reverse_ties=reverse)
                            for u, t, f in current:
                                independent.pin(u, t, f)
                            if (v, s, not bool(b)) in current:
                                assert lower == inf
                            else:
                                assert lower == independent.pin(v, s, bool(b))

    for length, k in ((5, 3), (12, 6), (27, 21)):
        graph = wide_exits(length, k)
        check_network(graph)
        tree = ScopeTree(Problem(graph, [0, 1]))
        upper = (length+1)//2
        assert tree.value == upper and pps(graph).solve(False) <= 1+1e-8
        certified, skip = tree.screen(upper, inherited=0)
        assert set(certified) == skip and all(v >= upper for v in certified.values())

    graph = normal_spines(1).graph
    tree = ScopeTree(Problem(graph, [0, 1]))
    native = pps(graph).solve(False)
    assert tree.value == 0 and isclose(native, 1.5)
    bounds, _ = tree.screen(3, inherited=1.5)
    assert min(bounds.values()) == 1.5


def check_projection():
    for size in (1, 2, 3, 4):
        symbols = tuple(range(size))
        rng = Random(77+size)
        for family in (stacked_galls(2), stacked_galls(1, diamond=True), alternating_spine(2)):
            graph = family.graph
            graph.labels = [None if label is None else rng.choice(symbols) for label in graph.labels]
            problem = Problem(graph, symbols)
            vertex = next(v for v in range(len(graph.labels))
                          if graph.labels[v] is None and v != graph.root)
            for pins in ([], [(vertex, 0, True)], [(graph.root, 0, False)],
                         [(vertex, 0, True), (vertex, 0, False)]):
                full = CachedJunction(problem)
                projection = projected_bounds(graph, symbols, pins)
                if len(pins) == 2:
                    assert all(pair == (inf, inf) for pair in projection.values())
                    continue
                for pin in pins:
                    full.pin(*pin)
                exact = full.branch_scores()
                assert projection.keys() == exact.keys()
                for k in projection:
                    for bound, value in zip(projection[k], exact[k], strict=True):
                        assert bound <= value
                if size == 2 and not pins:
                    assert projection == ScopeTree(problem).branch_scores()

    graph = wide_exits(7, 6)
    for symbols in ((0, 1), tuple(range(128))):
        scores = projected_bounds(graph, symbols)
        assert len(scores) == len(symbols)*graph.labels.count(None)
        assert min(min(pair) for pair in scores.values()) == 4


def main():
    check_projection()
    check_relaxation()
    check_sweeps()
    segment_table()
    studies = []
    for length in range(2, 11):
        studies.append(exact(alternating_spine(length).graph, (0, 1), 8))
        _, _, _, lp, lifted, opt = studies[-1]
        assert isclose(lp, 0.5, abs_tol=1e-8)
        assert isclose(lifted, (length+1)//2, abs_tol=1e-8)
        assert isclose(opt, lifted, abs_tol=1e-8)
    for depth in range(2, 10):
        for diamond in (False, True):
            studies.append(exact(stacked_galls(depth, diamond=diamond).graph, (0, 1), 8))
            _, _, _, lp, lifted, opt = studies[-1]
            assert isclose(lp, (2 if diamond else 1)/2**depth, abs_tol=1e-8)
            assert isclose(opt, 1, abs_tol=1e-8)
            if not diamond:
                assert isclose(lifted, 1, abs_tol=1e-8)
    for length in range(2, 8):
        graph = stacked_galls(length, diamond=True).graph
        terminal = len(graph.labels)-1
        graph.labels[next(v for v, state in enumerate(graph.labels)
                          if state == 0 and v != terminal)] = 2
        studies.append(exact(graph, (0, 1, 2), 8))
    for segments in range(1, 5):
        example = normal_spines(segments)
        graph = example.graph
        problem = Problem(graph, (0, 1))
        native = pps(graph).solve(False)
        strengthened = factor_bound(problem)
        try:
            CachedJunction(problem)
        except ValueError as error:
            assert "treewidth" in str(error)
        else:
            raise AssertionError("missing K4 minor")
        cache = CachedJunction(problem, spine_order(example))
        assert cache.decomposition.width == 3
        check_solution(problem, cache, segments + 2, [])
        assert isclose(pps(graph).solve(True), cache.value, abs_tol=1e-8)
        assert isclose(cache.lp_value(), cache.value, abs_tol=1e-8)
        if segments == 1:
            check_branch_scores(cache, [])
            v = example.hybrids[2][0]
            cache.pin(v, 0, True)
            check_branch_scores(cache, [(v, 0, True)])
            cache.pin(v, 0, None)
            assert cache.value == segments + 2
        assert isclose(native, 1.5, abs_tol=1e-8)
        assert isclose(strengthened, native, abs_tol=1e-8)

    print("Conditional optima, explicit orders and normal-spine bounds agree.")
    branch_count = 8 * len(studies)
    print(f"Checked {len(studies)} exact width-two instances, {branch_count} incremental "
          f"branch states and {sum(row[1] for row in studies)} pinned LP comparisons.")
    print(f"Refreshed {sum(row[0] for row in studies)} of {sum(row[2] for row in studies)} "
          "bag messages from full rebuilds.")


if __name__ == "__main__":
    main()
