"""Check returned witnesses and independently generate small binary graphs."""
import itertools
import random
from collections import deque
from fractions import Fraction
from realize import kraft, realize, quotients


def verify(matrix, witness):
    n = len(matrix)
    order = witness["order"]
    assert order >= n
    graph = [set() for _ in range(order)]
    for u, v in witness["edges"]:
        assert 0 <= u < order and 0 <= v < order and u != v and v not in graph[u]
        graph[u].add(v)
        graph[v].add(u)
    if n == 1:
        assert order == 1 and not graph[0] and not witness["paths"]
        return
    assert all(len(adj) == (1 if v < n else 3) for v, adj in enumerate(graph))
    reached, queue = {0}, deque([0])
    while queue:
        for v in graph[queue.popleft()] - reached:
            reached.add(v)
            queue.append(v)
    assert len(reached) == order
    pairs = set(itertools.combinations(range(n), 2))
    for p in witness["paths"]:
        pairs.remove((p[0], p[-1]))
        assert len(p) - 1 == matrix[p[0]][p[-1]] and len(set(p)) == len(p)
        assert all(v in graph[u] for u, v in zip(p, p[1:]))
    assert not pairs
    assert order <= n + 6 * sum(matrix[i][j] - 1 for i, j in itertools.combinations(range(n), 2))


def graphs(degrees):
    """Generate all simple labelled graphs with a fixed degree sequence."""
    def extend(i, needs, edges):
        if i == len(needs):
            yield edges
            return
        candidates = [j for j in range(i + 1, len(needs)) if needs[j]]
        for chosen in itertools.combinations(candidates, needs[i]):
            rest = needs.copy()
            for j in chosen:
                rest[j] -= 1
            yield from extend(i + 1, rest, edges + [(i, j) for j in chosen])
    yield from extend(0, list(degrees), [])


def path_lengths(graph, x, y):
    stack, result = [(x, frozenset([x]))], set()
    while stack:
        u, seen = stack.pop()
        if u == y:
            result.add(len(seen) - 1)
        else:
            stack.extend((v, seen | {v}) for v in graph[u] - seen)
    return sorted(result)


def matrix_for(n, lengths):
    matrix = [[0] * n for _ in range(n)]
    for (i, j), d in zip(itertools.combinations(range(n), 2), lengths, strict=True):
        matrix[i][j] = matrix[j][i] = d
    return matrix


def run():
    verify([[0]], realize([[0]]))
    for d in range(1, 40):
        m = matrix_for(2, [d])
        verify(m, realize(m))
    count, samples = 0, set()
    for n in range(2, 5):
        pairs = list(itertools.combinations(range(n), 2))
        for nodes in range(n, 9):
            if (n + 3 * (nodes - n)) % 2:
                continue
            for edges in graphs([1] * n + [3] * (nodes - n)):
                graph = [set() for _ in range(nodes)]
                for u, v in edges:
                    graph[u].add(v)
                    graph[v].add(u)
                rows = [path_lengths(graph, x, y) for x, y in pairs]
                if all(rows):
                    count += 1
                    samples.update((n, ds) for ds in itertools.product(*rows))
    for n, ds in samples:
        m = matrix_for(n, ds)
        verify(m, realize(m))
        verify(m, quotients(m))
    for ds in itertools.product(range(1, 6), repeat=3):
        m = matrix_for(3, ds)
        claimed, exact = realize(m), quotients(m)
        assert bool(claimed) == bool(exact)
        if claimed:
            verify(m, claimed)
    pairs = tuple(itertools.combinations(range(4), 2))
    for ds in itertools.product((2, 3), repeat=len(pairs)):
        # Length-two pairs share a support vertex. Length-three pairs need distinct adjacent supports.
        # Four singleton supports require degree four, while a single cherry forces a second cherry.
        cherries = [p for p, d in zip(pairs, ds, strict=True) if d == 2]
        expected = len(cherries) == 2 and len(set(cherries[0]) | set(cherries[1])) == 4
        m = matrix_for(4, ds)
        for solve in realize, quotients:
            witness = solve(m)
            assert (witness is not None) == expected
            if witness is not None:
                verify(m, witness)
    for lengths in itertools.product(range(6), repeat=4):
        assert kraft(lengths) == (sum(Fraction(1, 2 ** k) for k in lengths) <= 1)
    rng = random.Random(20261201)
    for n in range(3, 26):
        bound = 2 * (n - 2).bit_length() + 1
        m = matrix_for(n, [rng.randrange(bound, bound + 14) for _ in itertools.combinations(range(n), 2)])
        verify(m, realize(m))
    # Two forced cherries saturate a taxon's unique neighbor. The remaining
    # pair must therefore also have distance two; its Kraft row tests can pass.
    m = matrix_for(3, [2, 2, 7])
    assert realize(m) is None and quotients(m) is None
    print(f"{count} labelled graph instances and {len(samples)} positive matrices passed.")
    print("Three-taxon boundaries, four-taxon support vertices, Kraft rows, large-distance witnesses, "
          "two-taxon lengths and the singleton passed.")


if __name__ == "__main__":
    run()
