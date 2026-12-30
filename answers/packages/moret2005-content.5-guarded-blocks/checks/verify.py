"""Check guarded-block costs using unrestricted signed reversal and DCJ graphs."""

from functools import cache
from heapq import heapify, heappop, heappush
from itertools import combinations, product


def flipped(word):
    return tuple(-x for x in reversed(word))


def genome(guards, blocks, orientations):
    out = list(guards[0])
    for i, bit in enumerate(orientations):
        out.extend(flipped(blocks[i]) if bit else blocks[i])
        out.extend(guards[i+1])
    return tuple(out)


def edge(a, b):
    return (min(a, b), max(a, b))


def adjacencies(word, circular=False, caps=False):
    left = [(abs(x), x < 0) for x in word]
    right = [(abs(x), x > 0) for x in word]
    edges = {edge(a, b) for a, b in zip(right, left[1:])}
    if circular:
        edges.add(edge(right[-1], left[0]))
    if caps:
        edges.update([edge((0, 0), left[0]), edge(right[-1], (len(word)+1, 0))])
    return frozenset(edges)


@cache
def reversals(word):
    return tuple(word[:i] + flipped(word[i:j]) + word[j:]
                 for i, j in combinations(range(len(word)+1), 2))


def canonical_circle(word):
    return min(s[i:]+s[:i] for s in [word, flipped(word)] for i in range(len(s)))


@cache
def circular_reversals(word):
    return tuple({canonical_circle(next_word)
                  for i in range(len(word)) for next_word in reversals(word[i:]+word[:i])})


def dcj_graph(markers):
    all_ends = {(i, b) for i in range(1, markers+1) for b in (0, 1)}

    @cache
    def neighbors(joints):
        result = set()
        free = all_ends - {x for ab in joints for x in ab}
        for a, b in combinations(free, 2):
            result.add(joints | {edge(a, b)})
        for ab in joints:
            a, b = ab
            result.add(joints - {ab})
            for c in free:
                result.add(joints - {ab} | {edge(a, c)})
                result.add(joints - {ab} | {edge(b, c)})
        for ab, cd in combinations(joints, 2):
            a, b = ab
            c, d = cd
            result.add(joints - {ab, cd} | {edge(a, c), edge(b, d)})
            result.add(joints - {ab, cd} | {edge(a, d), edge(b, c)})
        return tuple(result)

    return neighbors


def min_plus(neighbors, costs, weight=1):
    """Change every seed cost by adding the shortest distance from that seed."""
    queue = [(cost, state) for state, cost in costs.items()]
    heapify(queue)
    values = costs.copy()
    while queue:
        value, a = heappop(queue)
        if value != values[a]:
            continue
        for b in neighbors(a):
            nxt = value + weight
            if b not in values or nxt < values[b]:
                values[b] = nxt
                heappush(queue, (nxt, b))
    return values


def check_complete_states(code, neighbors, features, encode, informative):
    refs = [encode(w) for w in code]
    original = set(refs)
    for a in refs:
        for b in neighbors(a):
            changes = len((features(a) ^ features(b)) & informative)
            assert changes <= 4
            if b not in original:
                assert changes <= 2

    def hamming(a, b):
        return (a ^ b).bit_count()

    distances = [min_plus(neighbors, {source: 0}) for source in refs]
    for i, j in combinations(range(len(refs)), 2):
        assert distances[i][refs[j]] == hamming(i, j)
        for arbitrary in distances[i]:
            if distances[i][arbitrary] + distances[j][arbitrary] == hamming(i, j):
                assert arbitrary in original

    for tips in product(range(len(refs)), repeat=3):
        values = {g: sum(distances[i][g] for i in tips) for g in distances[0]}
        minimum = min(values.values())
        medians = {g for g, value in values.items() if value == minimum}
        a, b, c = tips
        assert medians == {refs[(a & b) | (a & c) | (b & c)]}

    total = 0
    for weights in [(1, 1, 1, 1, 1), (2, 4, 3, 1, 2)]:
        pl, pr, ql, qr, middle = weights
        states = distances[0]
        # Save the exact message from each two-tip subtree over all genomes.
        messages = {}
        for i, j in product(range(len(refs)), repeat=2):
            left = {g: pl*distances[i][g]+pr*distances[j][g] for g in states}
            right = {g: ql*distances[i][g]+qr*distances[j][g] for g in states}
            messages[i, j] = (left, min_plus(neighbors, right, middle))
        for i, j, k, l in product(range(len(refs)), repeat=4):
            left, right = messages[i, j][0], messages[k, l][1]
            values = {g: left[g]+right[g] for g in states}
            numerical = min(values.values())
            restricted = min(pl*hamming(i, x) + pr*hamming(j, x) +
                             ql*hamming(k, y) + qr*hamming(l, y) + middle*hamming(x, y)
                             for x, y in product(range(len(refs)), repeat=2))
            assert numerical == restricted
            assert all(g in original for g, v in values.items() if v == numerical)
            total += 1
    return len(distances[0]), total


def guarded_strips(templates):
    first = templates[0]
    common = set.intersection(*(set(adjacencies(w)) for w in templates))
    strips = []
    start = 0
    for i, (a, b) in enumerate(zip(first, first[1:]), 1):
        if not adjacencies((a, b)) <= common:
            strips.append(first[start:i])
            start = i
    strips.append(first[start:])
    orientation = [set() for _ in strips]
    for template in templates:
        offset = 0
        for i, strip in enumerate(strips):
            segment = template[offset:offset+len(strip)]
            if segment == strip:
                orientation[i].add(0)
            elif segment == flipped(strip):
                orientation[i].add(1)
            else:
                return None
            offset += len(strip)
    variable = [len(mark) > 1 for mark in orientation]
    return None if variable[0] or variable[-1] or any(a and b for a, b in zip(variable, variable[1:])) else strips


def check_three_cut_events(code, informative):
    for word in code:
        old = adjacencies(word)
        for i, j, k in combinations(range(len(word) + 1), 3):
            first, second = word[i:j], word[j:k]
            for a, b in product((False, True), repeat=2):
                other = (word[:i] + (flipped(second) if a else second) +
                         (flipped(first) if b else first) + word[k:])
                assert len((old ^ adjacencies(other)) & informative) < 6


def check_unguarded():
    route = [(1, 2, 3, 4), (-3, -2, -1, 4), (-3, -4, 1, 2),
             (-1, 4, 3, 2), (-1, -2, -3, -4)]
    assert all(b in reversals(a) for a, b in zip(route, route[1:]))
    da, db = min_plus(reversals, {route[0]: 0}), min_plus(reversals, {route[-1]: 0})
    assert da[route[-1]] == 4
    assert da[route[1]] + db[route[1]] == 4


if __name__ == "__main__":
    code = [genome(((1,), (3,), (5,)), ((2,), (4,)), bits)
            for bits in product((0, 1), repeat=2)]
    informative = adjacencies(code[0]) ^ adjacencies(code[-1])
    results = []
    for name, neighbors, features, encode in [
            ("linear", reversals, adjacencies, lambda w: w),
            ("circular", circular_reversals, lambda w: adjacencies(w, circular=True), canonical_circle),
            ("DCJ", dcj_graph(5), lambda matching: matching, adjacencies)]:
        states, instances = check_complete_states(code, neighbors, features, encode, informative)
        results.append((name, states, instances))
    large_code = [
        genome(((1, 2), (6,), (11,)), ((3, 4, 5), (7, -8, 9, 10)), bits)
        for bits in product((0, 1), repeat=2)
    ]
    assert guarded_strips(large_code) == [(1, 2), (3, 4, 5), (6,), (7, -8, 9, 10), (11,)]
    check_three_cut_events(code, informative)
    check_unguarded()
    for model, states, instances in results:
        print(f"{model}: {states} unrestricted genomes and {instances} weighted quartet profiles checked")
    print("Checked all equal-weight medians in these layouts, the exit bound, recognition and the unguarded route.")
