"""Reproduce the certificates and the two small exhaustive lower bounds in paper.tex."""

from collections import defaultdict
from itertools import combinations, permutations


def subsets(n, size):
    return [sum(1 << i for i in choice) for choice in combinations(range(n), size)]


def partitions(n, k):
    """Unlabelled partitions as color-class masks, ordered by first occurrence."""
    def grow(vertex, blocks):
        if len(blocks) + n - vertex < k:
            return
        if vertex == n:
            if len(blocks) == k:
                yield tuple(blocks)
            return
        bit = 1 << vertex
        for index in range(len(blocks)):
            blocks[index] |= bit
            yield from grow(vertex + 1, blocks)
            blocks[index] ^= bit
        if len(blocks) < k:
            blocks.append(bit)
            yield from grow(vertex + 1, blocks)
            blocks.pop()

    yield from grow(0, [])


def transversal_index(n, k):
    """One bit per possible edge. Store all edges that meet a given class."""
    edges = subsets(n, k)
    by_vertex = [sum(1 << i for i, e in enumerate(edges) if e & (1 << v))
                 for v in range(n)]
    meets = [0]
    for mask in range(1, 1 << n):
        bit = mask & -mask
        meets.append(meets[mask ^ bit] | by_vertex[bit.bit_length() - 1])

    def transversals(blocks):
        result = (1 << len(edges)) - 1
        for block in blocks:
            result &= meets[block]
        return result

    return edges, transversals


def encode(edges, family):
    return sum(1 << i for i, edge in enumerate(edges) if edge in family)


def digits(words):
    return {sum(1 << int(x) for x in word) for word in words.split()}


def develop(modulus, bases):
    """Points >= modulus are fixed by the cyclic action."""
    return {sum(1 << ((x + t) % modulus if x < modulus else x) for x in base)
            for t in range(modulus) for base in bases}


def examples():
    return {
        4: digits("0123"),
        5: digits("0123 0124 0134 0234"),
        7: digits("0123 0145 0246 0356 2345 1346 1256 0135 0146 0234 0256 3456 1245 1236"),
        8: digits("0124 0126 0135 0137 0167 0234 0237 0245 0346 0356 0457 0567 "
                  "1235 1236 1247 1257 1345 1456 1467 2346 2357 2456 2567 3457 3467"),
        9: develop(9, [(0, 1, 2, 4), (0, 1, 2, 6), (0, 1, 3, 6), (0, 1, 5, 7)]),
        10: {sum(1 << (x ^ t) for x in base) for t in (0, 1) for base in
             [(0, 1, 2, 3), (0, 1, 2, 8), (0, 1, 4, 6), (0, 1, 6, 8),
              (0, 2, 3, 5), (0, 2, 4, 7), (0, 2, 4, 9), (0, 2, 5, 6),
              (0, 2, 7, 8), (0, 3, 4, 5), (0, 3, 4, 6), (0, 3, 6, 7),
              (0, 3, 8, 9), (0, 4, 5, 7), (0, 4, 8, 9), (0, 5, 6, 8),
              (0, 5, 8, 9), (0, 6, 7, 9), (2, 3, 4, 9), (2, 3, 6, 9),
              (2, 4, 6, 7), (2, 4, 6, 8), (2, 5, 6, 9), (2, 5, 7, 9),
              (2, 6, 8, 9), (4, 5, 6, 9), (4, 5, 8, 9), (6, 7, 8, 9)]},
        11: develop(9, [(0, 1, 2, 4), (0, 1, 2, 7), (0, 1, 3, 9), (0, 1, 4, 6),
                       (0, 1, 5, 10), (0, 1, 7, 10), (0, 2, 5, 9), (0, 3, 6, 10),
                       (0, 4, 9, 10)]),
        13: develop(13, [(0, 1, 2, 8), (0, 1, 3, 5), (0, 1, 4, 6), (0, 1, 4, 8),
                         (0, 1, 5, 11), (0, 1, 6, 11), (0, 1, 7, 10), (0, 1, 8, 10),
                         (0, 1, 9, 11), (0, 2, 6, 10)]),
        12: develop(11, [(0, 1, 2, 4), (0, 1, 2, 6), (0, 1, 3, 7), (0, 1, 3, 8),
                         (0, 1, 4, 11), (0, 1, 5, 11), (0, 1, 7, 9), (0, 2, 5, 8),
                         (0, 2, 7, 11)]),
    }


def six_minimum():
    edges, transversals = transversal_index(6, 4)
    cuts = [transversals(p) for p in partitions(6, 4)]
    for size in (8, 9):
        for indices in combinations(range(len(edges)), size):
            mask = sum(1 << i for i in indices)
            if all(mask & cut for cut in cuts):
                assert size == 9
                return {edges[i] for i in indices}
    raise AssertionError("missing six-taxon upper witness")


def connected_six(graph):
    reached = 1
    while True:
        old = reached
        for edge in graph:
            if edge & reached:
                reached |= edge
        if reached == old:
            return reached == 63


def graph_representatives(pairs):
    rank = {p: i for i, p in enumerate(pairs)}
    relabelings = [{p: sum(1 << perm[i] for i in range(6) if p & (1 << i)) for p in pairs}
                   for perm in permutations(range(6))]
    seen = set()
    for graph in combinations(pairs, 6):
        if graph in seen or not connected_six(graph):
            continue
        for perm in relabelings:
            seen.add(tuple(sorted((perm[p] for p in graph), key=rank.get)))
        yield graph


def degrees(family):
    return tuple(sum(1 for e in family if e & (1 << i)) for i in range(6))


def eight_lower():
    pairs = subsets(6, 2)
    options = defaultdict(list)
    for triples in combinations(subsets(6, 3), 6):
        options[degrees(triples)].append(triples)
    triples7, cuts7 = transversal_index(7, 3)
    quads8, cuts8 = transversal_index(8, 4)
    local_cuts = [cuts7(p) for p in partitions(7, 3)]
    global_cuts = [cuts8(p) for p in partitions(8, 4)]
    matchings = [set(m) for m in combinations(pairs, 3) if m[0] | m[1] | m[2] == 63]
    rows = []
    for graph in graph_representatives(pairs):
        deg = degrees(graph)
        common = encode(triples7, {p | 64 for p in graph})
        uncovered = [cut for cut in local_cuts if not common & cut]
        viable = []
        for triples in options[tuple(5 - d for d in deg)]:
            signature = encode(triples7, triples)
            if all(signature & cut for cut in uncovered):
                viable.append(triples)
        candidates = 0
        residual_degree = {p: sum(4 - deg[i] for i in range(6) if p & (1 << i))
                           for p in pairs}
        for i, left in enumerate(viable):
            for right in viable[i:]:
                codegree = {p: sum(p & t == p for t in (*left, *right)) for p in pairs}
                for matching in matchings:
                    value = {p: 5 + (p in matching) - (p in graph) - codegree[p]
                                - 6 + residual_degree[p] for p in pairs}
                    if any(v not in (0, 1) for v in value.values()):
                        continue
                    residual = {63 ^ p for p in pairs if value[p]}
                    assert len(residual) == 6
                    family = (residual | {p | 192 for p in graph} |
                              {t | 64 for t in left} | {t | 128 for t in right})
                    assert len(family) == 24
                    signature = encode(quads8, family)
                    assert any(not signature & cut for cut in global_cuts)
                    candidates += 1
        rows.append((len(viable), candidates))
    assert len(rows) == 13 and sum(count for _, count in rows) == 291
    print(f"Eight-taxon lower census (viable links, candidates): {rows}")


def check():
    families = examples()
    families[6] = six_minimum()
    expected = {4: (1, 1), 5: (4, 10), 6: (9, 65), 7: (14, 350), 8: (25, 1701),
                9: (36, 7770), 10: (53, 34105), 11: (75, 145750), 12: (99, 611501), 13: (130, 2532530)}
    for n, (size, num_partitions) in expected.items():
        edges, transversal = transversal_index(n, 4)
        family = families[n]
        assert len(family) == size and family <= set(edges)
        mask = encode(edges, family)
        count = 0
        for cut in partitions(n, 4):
            assert mask & transversal(cut), (n, cut)
            count += 1
        assert count == num_partitions
        print(f"{n} taxa, {len(family)} quartets, all {count} partitions crossed")
    eight_lower()


if __name__ == "__main__":
    check()
