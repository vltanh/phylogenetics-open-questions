"""Cross-check amplification by shortest paths on the alignment grid."""

from heapq import heappush, heappop
from itertools import combinations, combinations_with_replacement, product
from encode import pack


def unit(a, b):
    return int(a != b)


def line(a, b):
    """The binary metric of Table 2 with a marker at distance two."""
    if a == b:
        return 0
    if "#" in (a, b):
        return 2
    return abs("-ba".index(a) - "-ba".index(b))


def optimum(words, d):
    """Use unordered pairs, including all simultaneous nonempty row moves."""
    k = len(words)
    goal = tuple(map(len, words))
    origin = (0,) * k
    todo = [(0, origin)]
    best = {origin: 0}
    moves = list(product((0, 1), repeat=k))[1:]
    pairs = list(combinations(range(k), 2))
    costs = {}
    while todo:
        price, pos = heappop(todo)
        if price != best[pos]:
            continue
        if pos == goal:
            return price
        for move in moves:
            u = tuple(i+j for i, j in zip(pos, move))
            if any(i > j for i, j in zip(u, goal)):
                continue
            column = tuple(w[i] if take else "-" for w, i, take in zip(words, pos, move))
            if column not in costs:
                costs[column] = sum(d(column[i], column[j]) for i, j in pairs)
            value = price + costs[column]
            if u not in best or value < best[u]:
                best[u] = value
                heappush(todo, (value, u))
    raise AssertionError("Missing terminal state")


def check():
    for d, diameter in ((unit, 1), (line, 2)):
        erase = lambda x: "-" if x == "#" else x
        for x, y, z in product("ab-#", repeat=3):
            assert d(x, y) <= d(x, z) + d(z, y)
            assert d(erase(x), erase(y)) <= d(x, y) <= diameter
        for words in combinations_with_replacement(["", "a", "b", "ab", "ba"], 2):
            v = optimum(words, d)
            assert optimum(words * 2, d) == 4*v
        for words in (["", "a"], ["ab", "ba"], ["a", "b", "a"]):
            target = optimum(words, d)
            coded = pack(words, 2, diameter)
            assert optimum(coded, d) == 2 * target
            assert [(len(x) - 2*len(w)) for w, x in zip(words, coded)] == [
                12 * 4 * 3 * 2 * diameter * len(words)**2 * max(map(len, words))
            ] * len(words)
    assert optimum(pack(["", ""], 4), unit) == 0
    print("Metric, replication, marker length and exact optimum checks passed.")


if __name__ == "__main__":
    check()
