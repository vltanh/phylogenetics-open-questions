"""Exact per-family verification independent of shared scoring states."""

from functools import cache
from itertools import product
from random import Random

from batch_poa import Graph, from_aligned_rows, identity_profiles, quotient, search


def paths_by_end(graph):
    ending = []
    for v, parents in enumerate(graph.pred):
        paths = [(v,)]
        for u in parents:
            paths.extend(path + (v,) for path in ending[u])
        ending.append(paths)
    return ending


def align_word(query, profiles, gaps):
    """Independent exhaustive move recurrence on one fixed path and substring."""
    oi, ei, od, ed = gaps

    @cache
    def finish(i, j, mode):
        if i == len(query) and j == len(profiles):
            return 0
        choices = []
        if i < len(query) and j < len(profiles):
            choices.append(profiles[j][query[i]] + finish(i + 1, j + 1, 0))
        if i < len(query):
            choices.append(finish(i + 1, j, 1) - (ei if mode == 1 else oi))
        if j < len(profiles):
            choices.append(finish(i, j + 1, 2) - (ed if mode == 2 else od))
        return max(choices)

    return finish(0, 0, 0)


def reference(graph, query, gaps):
    scores = []
    for end_paths in paths_by_end(graph):
        for path in end_paths:
            profiles = tuple(graph.scores[v] for v in path)
            for i in range(len(query)):
                for j in range(i + 1, len(query) + 1):
                    scores.append(align_word(query[i:j], profiles, gaps))
    return max(0, max(scores, default=0))


def path_check(graphs, batch):
    combined = paths_by_end(batch.graph)
    count = 0
    for family, graph in enumerate(graphs):
        original_paths = paths_by_end(graph)
        projection = batch.projections[family]
        for vertex, paths in enumerate(original_paths):
            actual = {tuple(projection[u] for u in path) for path in paths}
            expected = set(combined[projection[vertex]])
            assert actual == expected
            for p in expected:
                lift = batch.lift(family, p, end_vertex=vertex)
                assert lift in paths and tuple(projection[v] for v in lift) == p
                assert tuple(batch.graph.scores[v] for v in p) == tuple(
                    graph.scores[v] for v in lift
                )
                count += 1
    return count


def random_scans():
    rng = Random(180414)
    scores = 0
    paths = 0
    cutoffs = 0
    for _ in range(90):
        n_families = rng.randrange(1, 5)
        palette = tuple(
            tuple(rng.randrange(-3, 5) for _ in range(3)) for _ in range(4)
        )
        graphs = []
        for _ in range(n_families):
            nodes = rng.randrange(0, 6)
            parents = tuple(
                tuple(u for u in range(v) if rng.randrange(2)) for v in range(nodes)
            )
            graphs.append(Graph(tuple(rng.choice(palette) for _ in parents), parents))
            if rng.randrange(2):
                graphs.append(graphs[-1])
        batch = quotient(graphs)
        reverse = quotient([graph.reverse() for graph in graphs])
        paths += path_check(graphs, batch)
        paths += path_check([graph.reverse() for graph in graphs], reverse)
        for _ in range(4):
            query = tuple(rng.randrange(3) for _ in range(rng.randrange(6)))
            gaps = tuple(rng.randrange(4) for _ in range(4))
            expected = {
                f: reference(graph, query, gaps) for f, graph in enumerate(graphs)
            }
            assert search(batch, query, gaps) == expected
            assert search(reverse, query[::-1], gaps) == expected
            for threshold in range(1, max(expected.values()) + 2):
                assert search(batch, query, gaps, threshold) == {
                    f: value for f, value in expected.items() if value >= threshold
                }
                cutoffs += 1
            scores += len(graphs)
    print(f"{scores} exact family scores in both orientations")
    print(f"{paths} quotient-to-original path lifts")
    print(f"{cutoffs} exact score-threshold queries")


def prefix_work_case():
    all_checks = 0
    profiles = identity_profiles("01")
    for s in range(1, 8):
        size = 2**s
        for prefix_length in (1, 7, 29):
            prefix = "0" * prefix_length
            rows = ["".join(tail) for tail in product("01", repeat=s)]
            graphs = [from_aligned_rows((prefix + tail,), profiles) for tail in rows]
            batch = quotient(graphs)
            assert len(batch.graph.pred) == prefix_length + 2 * size - 2
            assert batch.graph.work_size() == 2 * (prefix_length + 2 * size - 2) - 1
            assert sum(map(len, batch.postings)) == size * (s + 1)
            assert sum(graph.work_size() for graph in graphs) == size * (
                2 * (prefix_length + s) - 1
            )
            all_checks += 1
    print(f"{all_checks} prefix-and-suffix work-count identities")


def binary_components(allowed):
    pred = []
    scores = []
    profiles = identity_profiles((0, 1), match=1, mismatch=-1)
    for layer_options in allowed:
        previous = ()
        for layer in layer_options:
            here = []
            for bit in layer:
                here.append(len(pred))
                pred.append(previous)
                scores.append(profiles[bit])
            previous = tuple(here)
    return Graph(tuple(scores), tuple(pred))


def invalid_assignments_graph(clauses, bits):
    components = []
    for clause in clauses:
        required = {i: set() for i in range(1, bits + 1)}
        for literal in clause:
            required[abs(literal)].add(int(literal < 0))
        if all(len(options) <= 1 for options in required.values()):
            components.append(
                [tuple(options) if options else (0, 1) for options in required.values()]
            )
    return binary_components(components)


def check_cnf():
    rng = Random(1482)
    checks = 0
    cases = 0
    for bits in range(1, 5):
        signs = [i for i in range(-bits, bits + 1) if i]
        fixed_cases = [
            (),
            ((),),
            tuple((bit,) for bit in range(1, bits + 1)),
            ((1,), (-1,)),
            ((1, -1),),
        ]
        random_cases = [
            [rng.choices(signs, k=rng.randrange(1, bits + 2)) for _ in range(5)]
            for _ in range(20)
        ]
        complete = binary_components([[(0, 1)] * bits])
        for clauses in fixed_cases + random_cases:
            batch = quotient([complete, invalid_assignments_graph(clauses, bits)])
            any_satisfying = False
            gap = (1, 1, 1, 1)
            for x in product((0, 1), repeat=bits):
                satisfies = all(
                    any(x[abs(literal) - 1] == int(literal > 0) for literal in clause)
                    for clause in clauses
                )
                actual = search(batch, x, gap)
                assert actual[0] == bits and (actual[1] == bits) == (not satisfies)
                any_satisfying |= satisfies
                checks += 1
            for length in range(bits):
                if not any_satisfying:
                    for x in product((0, 1), repeat=length):
                        actual = search(batch, x, gap)
                        assert actual[0] == actual[1] == length
                        checks += 1
            cases += 1
    print(f"{checks} query certificates from {cases} CNF reductions")


if __name__ == "__main__":
    random_scans()
    prefix_work_case()
    check_cnf()
