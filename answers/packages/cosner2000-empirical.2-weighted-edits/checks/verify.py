"""Exact finite tests for the weighted approximation constituents."""

from collections import Counter
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from weighted_edits import Move, apply, breakpoints, invert, inversions_for, strip_order, three_block_table


def sequence(word, moves):
    for move in moves:
        word = apply(word, move)
    return word


def exact_distances(n, weights):
    identity = tuple(range(1, n + 1))
    generators = [Move("R", a, b) for a, b in combinations(range(n + 1), 2)]
    generators += [Move(kind, a, b, c) for a, b, c in combinations(range(n + 1), 3)
                   for kind in ("T", "I-left", "I-right")]
    heap = [(0, identity)]
    best = {identity: 0}
    while heap:
        cost, word = heappop(heap)
        if cost != best[word]:
            continue
        for move in generators:
            next_word = apply(word, move)
            new_cost = cost + weights[move.kind[0]]
            if next_word not in best or new_cost < best[next_word]:
                best[next_word] = new_cost
                heappush(heap, (new_cost, next_word))
    return best


def check_substitutions():
    table = three_block_table()
    assert Counter(map(len, table.values())) == {0: 1, 1: 8, 2: 26, 3: 13}
    for target, path in table.items():
        assert sequence((1, 2, 3), path) == target
    word = (1, -2, 3, -4, 5, -6)
    for a, b, c in combinations(range(len(word) + 1), 3):
        for kind in ("T", "I-left", "I-right"):
            move = Move(kind, a, b, c)
            assert sequence(word, inversions_for(move)) == apply(word, move)
        assert sequence(word, [Move("I-left", a, b, c),
                               Move("I-left", a, a + c - b, c)]) == apply(
                                   word, Move("revrev", a, b, c))
    print("PASS: all 48 signed-block moves and exact reversal replacement identities")


def circular_representative(word):
    return min(w[s:] + w[:s] for w in (word, invert(word)) for s in range(len(w)))


def circular_distances(n, weights):
    identity = circular_representative(tuple(range(1, n + 1)))
    generators = [Move("R", 0, end) for end in range(1, n)]
    generators += [Move(kind, 0, split, end) for split, end in combinations(range(1, n), 2)
                   for kind in ("T", "I-left", "I-right")]
    best = {identity: 0}
    heap = [(0, identity)]
    while heap:
        cost, word = heappop(heap)
        if cost != best[word]:
            continue
        for start in range(n):
            rotated = word[start:] + word[:start]
            for move in generators:
                next_word = circular_representative(apply(rotated, move))
                price = cost + weights[move.kind[0]]
                if next_word not in best or price < best[next_word]:
                    best[next_word] = price
                    heappush(heap, (price, next_word))
    return best


def check_circular_windows():
    for n in (1, 2, 3):
        distances = circular_distances(n, {"R": 100, "T": 100, "I": 1})
        assert len(distances) == (1, 2, 8)[n - 1]
    assert distances[circular_representative((1, 3, 2))] == 100
    for target, path in three_block_table().items():
        start = (1, 2, 3, 4)
        assert sequence(start, path) == target + (4,)
        assert all(0 <= mv.a < mv.b < mv.c < len(start) for mv in path)


def check_strip_approximation():
    worst = Fraction(0)
    for n in range(2, 5):
        identity = tuple(range(1, n + 1))
        for r, i in product((1, 2, 7, 100), repeat=2):
            costs = {"R": r, "T": 1, "I": i}
            best = exact_distances(n, costs)
            for word, optimum in best.items():
                moves = strip_order(word, r, i)
                assert sequence(word, moves) == identity
                cost = sum(costs[move.kind[0]] for move in moves)
                if optimum:
                    worst = max(worst, Fraction(cost, optimum))
                b = breakpoints(word)
                if any(x < 0 for x in word):
                    s = min(r, i)
                    lower = ((b + 2) // 3 - 1) + s
                    assert lower <= optimum
                    limit = b + 1 + s if any(x > 0 for x in word) else b - 1 + 2 * s
                    assert cost <= limit
                assert cost <= 5 * optimum
    print(f"PASS: strip guarantee checked against exact distances, worst observed ratio {worst}")


def check_empirical_ratio():
    reversal = exact_distances(3, {"R": 1, "T": 100, "I": 100})
    assert min(reversal[(1, 3, 2)], reversal[invert((1, 3, 2))]) == 3
    assert min(reversal[(1, 3, -2)], reversal[invert((1, 3, -2))]) == 2
    for n in range(2, 5):
        reversal = exact_distances(n, {"R": 1, "T": 100, "I": 100})
        at_two = exact_distances(n, {"R": 10, "T": 20, "I": 20})
        empirical = exact_distances(n, {"R": 10, "T": 21, "I": 21})
        exact_band = exact_distances(n, {"R": 1, "T": 3, "I": 2})
        assert exact_band == reversal
        for word, opt in empirical.items():
            assert 70 * reversal[word] <= opt * 10
            assert 20 * opt <= 21 * at_two[word]
            assert opt >= at_two[word]
    print("PASS: exact reversal region, necessity witnesses and empirical weight ratios")


if __name__ == "__main__":
    check_substitutions()
    check_circular_windows()
    check_strip_approximation()
    check_empirical_ratio()
