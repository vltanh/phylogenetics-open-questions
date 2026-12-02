"""Check signed dictionary decoding and all-optima occurrence certificates."""

from dataclasses import dataclass
from itertools import product
from random import Random


@dataclass(frozen=True)
class Edge:
    start: int
    end: int
    block: tuple[int, int] | None
    cost: int

    @property
    def score(self):
        return (self.end - self.start, -self.cost) if self.block is not None else (0, 0)


def oriented(dictionary):
    return {(i, direction): word if direction == 1 else word[::-1]
            for i, word in enumerate(dictionary) for direction in (1, -1)}


def banded_prefix_distances(word, text, cap):
    too_far = cap + 1
    previous = {j: j for j in range(min(len(text), cap) + 1)}
    for i, symbol in enumerate(word, 1):
        current = {}
        for j in range(max(0, i - cap), min(len(text), i + cap) + 1):
            value = min(previous.get(j, too_far) + 1,
                        current.get(j - 1, too_far) + 1)
            if j:
                value = min(value, previous.get(j - 1, too_far) + (symbol != text[j - 1]))
            current[j] = min(too_far, value)
        previous = current
    return previous


def candidates(sequence, dictionary, cap):
    adjacency = [[] for _ in range(len(sequence) + 1)]
    words = oriented(dictionary)
    for a in range(len(sequence)):
        adjacency[a].append(Edge(a, a + 1, None, 0))
        for block, word in words.items():
            text = sequence[a:a + len(word) + cap]
            for length, cost in banded_prefix_distances(word, text, cap).items():
                if length > 0 and cost <= cap:
                    adjacency[a].append(Edge(a, a + length, block, cost))
    return adjacency


def add(*scores):
    return tuple(sum(values) for values in zip(*scores))


def certificate(edges):
    n = len(edges) - 1
    f = [None] * (n + 1)
    c = [0] * (n + 1)
    f[0], c[0] = (0, 0), 1
    for a, row in enumerate(edges):
        for edge in row:
            score = add(f[a], edge.score)
            b = edge.end
            if f[b] is None or score > f[b]:
                f[b], c[b] = score, c[a]
            elif score == f[b]:
                c[b] += c[a]
    g = [None] * (n + 1)
    d = [0] * (n + 1)
    g[n], d[n] = (0, 0), 1
    for a in range(n - 1, -1, -1):
        for edge in edges[a]:
            score = add(edge.score, g[edge.end])
            if g[a] is None or score > g[a]:
                g[a], d[a] = score, d[edge.end]
            elif score == g[a]:
                d[a] += d[edge.end]
    assert f[n] == g[0] and c[n] == d[0]
    any_optimum, all_optima = set(), set()
    for row in edges:
        for edge in row:
            a, b = edge.start, edge.end
            if add(f[a], edge.score, g[b]) == f[n]:
                any_optimum.add(edge)
                if c[a] * d[b] == c[n]:
                    all_optima.add(edge)
    return f[n], c[n], any_optimum, all_optima


def full_edit(a, b):
    previous = list(range(len(b) + 1))
    for i, x in enumerate(a, 1):
        current = [i]
        for j, y in enumerate(b, 1):
            current.append(min(previous[j] + 1, current[j - 1] + 1,
                               previous[j - 1] + (x != y)))
        previous = current
    return previous[-1]


def enumerate_paths(edges, a=0, score=(0, 0), route=()):
    if a == len(edges) - 1:
        yield score, frozenset(route)
    for edge in edges[a]:
        yield from enumerate_paths(edges, edge.end, add(score, edge.score), route + (edge,))


def reference(sequence, dictionary, cap):
    n = len(sequence)
    rows = [[] for _ in range(n + 1)]
    for a in range(n):
        rows[a].append(Edge(a, a + 1, None, 0))
        for b in range(a + 1, n + 1):
            for label, word in oriented(dictionary).items():
                cost = full_edit(sequence[a:b], word)
                if cost <= cap:
                    rows[a].append(Edge(a, b, label, cost))
    routes = tuple(enumerate_paths(rows))
    optimum = max(score for score, _ in routes)
    best = [set(route) for score, route in routes if score == optimum]
    return rows, (optimum, len(best), set.union(*best), set.intersection(*best))


def check_five_edits(rng):
    dictionary = ("abcde", "FMNPQR", "0123456789", "uvwxy")
    base = [(i, 1) for i in range(len(dictionary))]
    words = oriented(dictionary)
    for _ in range(200):
        # Drop one block, transpose another, and invert a two-block run.
        sequence = base[:]
        sequence.pop(rng.randrange(4))
        sequence.insert(0, sequence.pop())
        sequence[1:] = [(i, -orientation) for i, orientation in reversed(sequence[1:])]
        # Copy a retained block, then add internal and terminal novel islands.
        sequence.insert(rng.randrange(4), rng.choice(sequence))
        sequence.insert(rng.randrange(1, len(sequence)), None)
        sequence.insert(0, None)
        sequence.append(None)
        tokens = []
        expected = []
        index = 0
        for block in sequence:
            token = "#" * rng.randrange(2, 14) if block is None else words[block]
            if block is not None:
                expected.append(Edge(index, index + len(token), block, 0))
            tokens.append(token)
            index += len(token)
        score, count, _, mandatory = certificate(candidates("".join(tokens), dictionary, 0))
        assert score[0] == sum(e.end - e.start for e in expected)
        assert count == 1
        assert {e for e in mandatory if e.block is not None} == set(expected)


def run():
    rng = Random(4231)
    comparisons = 0
    for n in range(7):
        for symbols in product("ab", repeat=n):
            sequence = "".join(symbols)
            for dictionary, cap in ((("ab", "aab"), 0), (("ab", "bba"), 1),
                                    (("aaa", "b"), 1)):
                adjacency = candidates(sequence, dictionary, cap)
                brute, expected = reference(sequence, dictionary, cap)
                assert [set(row) for row in adjacency] == [set(row) for row in brute]
                assert certificate(adjacency) == expected
                comparisons += 1
    check_five_edits(rng)
    print(f"{comparisons} exhaustive decoding cases and 200 five-edit synthetics")


if __name__ == "__main__":
    run()
