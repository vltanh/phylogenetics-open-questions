"""Independent full-cube oracles and large decomposable instances."""

from itertools import combinations, product
from random import Random
from time import perf_counter

from complete import DIPLOID, HAPLOID, bit, conflict_components, optimize


def agrees(row, phase, diploid):
    for i, symbol in enumerate(row):
        expected = sum(bit(x, i) for x in phase)
        if symbol != "?" and int(symbol) != expected:
            return False
    return len(phase) == (2 if diploid else 1)


def brute_score(rows, diploid, require_mutation=False):
    width = len(rows[0])
    vertices = range(2**width)
    # Exhaust subsets of cube vertices by cardinality, independent of the solver.
    for size in range(1, len(vertices)+1):
        for members in combinations(vertices, size):
            if require_mutation and any(len({bit(x, k) for x in members}) < 2 for k in range(width)):
                continue
            if diploid:
                options = product(members, repeat=2)
            else:
                options = ((u,) for u in members)
            choices = tuple(options)
            if any(not any(agrees(row, phase, diploid) for phase in choices) for row in rows):
                continue
            todo = [members[0]]
            visited = set(todo)
            pending = set(members) - visited
            for a in todo:
                adjacent = {b for b in pending if (a ^ b).bit_count() == 1}
                todo.extend(adjacent)
                visited.update(adjacent)
                pending.difference_update(adjacent)
            if not pending:
                return size - 1
    raise ValueError("Empty oracle problem")


def independent_forcing(row1, row2, diploid):
    allowed = []
    for a, b in zip(row1, row2):
        symbol = a+b
        limit = 2 if diploid else 1
        choices = []
        for phase in product(range(4), repeat=limit):
            if agrees(symbol, phase, diploid):
                choices.append(set(phase))
        allowed.append(choices)
    return any(len(set().union(*choice)) == 4 for choice in product(*allowed))


def verify(rows, diploid, expected, require_mutation=False):
    score, phased, edges, groups = optimize(rows, diploid, require_mutation=require_mutation)
    assert score == expected
    assert all(agrees(row, phase, diploid) for row, phase in zip(rows, phased))
    leaves = {word for phase in phased for word in phase}
    graph = {min(leaves): set()}
    assert sum(w for _, _, w in edges) == score
    for a, b, w in edges:
        assert (a ^ b).bit_count() == w
        graph.setdefault(a, set()).add(b)
        graph.setdefault(b, set()).add(a)
    assert leaves <= set(graph) and len(edges) == len(graph)-1
    todo = [min(leaves)]
    seen = set(todo)
    for a in todo:
        todo.extend(graph[a] - seen)
        seen.update(graph[a])
    assert seen == set(graph)
    if require_mutation:
        assert all(any(bit(x, k) != bit(min(leaves), k) for x in graph)
                   for k in range(len(rows[0])))
    return groups


def exhaustive():
    counts = []
    for diploid in (False, True):
        kind = "012?" if diploid else "01?"
        domains = ["".join(t) for t in product(kind, repeat=2)]
        count = 0
        for rows in product(domains, repeat=3):
            verify(rows, diploid, brute_score(rows, diploid))
            edge = bool(conflict_components(rows, DIPLOID if diploid else HAPLOID) == [[0, 1]])
            columns = tuple("".join(r) for r in zip(*rows))
            assert edge == independent_forcing(*columns, diploid)
            count += 1
        counts.append(count)
    print(f"{counts[0]:,} haploid and {counts[1]:,} diploid full-cube comparisons")


def randomized():
    rng = Random(94864)
    assembled = 0
    for diploid in (False, True):
        kind = "012?" if diploid else "01?"
        for _ in range(240):
            rows = ["".join(rng.choice(kind) for _ in range(3)) for _ in range(rng.randint(2, 7))]
            groups = verify(rows, diploid, brute_score(rows, diploid))
            assembled += len(groups) > 1
    special = [
        (["0000","1000","0100","1100","0010","0001","0011","0?00"], False, 6),
        (["0000","2000","0200","2200","0020","0002","0022","0?00"], True, 6),
        (["0000","1100","0011","1111"], False, 6),
        (["0000","2200","0022","2222"], True, 6),
    ]
    for rows, diploid, expected in special:
        assert brute_score(rows, diploid) == expected
        verify(rows, diploid, expected)
    print(f"484 additional full-cube comparisons, {assembled} random multicomponent assemblies")
    for diploid in (False, True):
        alphabet = "012?" if diploid else "01?"
        for _ in range(150):
            rows = ["".join(rng.choice(alphabet) for _ in range(3)) for _ in range(3)]
            verify(rows, diploid, brute_score(rows, diploid, True), True)
    print("300 further full-cube comparisons requiring a substitution at every site")


def workload():
    n_blocks = 48
    for diploid in (False, True):
        high = "2" if diploid else "1"
        rows = ["0" * (2*n_blocks)]
        for k in range(n_blocks):
            for pair in (high+"0","0"+high,high*2, "0?", "??"):
                rows.append("0"*(2*k) + pair + "0"*(2*n_blocks-2*k-2))
        start = perf_counter()
        groups = verify(rows, diploid, 3 * n_blocks)
        elapsed = perf_counter() - start
        assert len(groups) == n_blocks and all(len(c) == 2 for c in groups)
        print(f"{len(rows)} {'diploid' if diploid else 'haploid'} rows, {2*n_blocks} sites "
              f"in {len(groups)} components, exact score {3*n_blocks} in {elapsed:.3f}s")


if __name__ == "__main__":
    exhaustive()
    randomized()
    workload()
