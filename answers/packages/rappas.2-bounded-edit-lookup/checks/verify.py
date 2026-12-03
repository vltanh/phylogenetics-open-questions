"""Independent full-table edit DP, all small read edits, and the paper's example."""

from fractions import Fraction as F
from itertools import product
import json
from random import Random

from edit_lookup import EditFactors, EditLookup


def strings(alphabet, minimum, maximum):
    for length in range(minimum, maximum + 1):
        for symbols in product(alphabet, repeat=length):
            yield "".join(symbols)


def full_alignment_dp(reference, query, factors):
    """Forward reference-to-query DP without threshold pruning or edit radius."""
    dp = [[F(0) for _ in range(len(query) + 1)] for _ in range(len(reference) + 1)]
    dp[0][0] = F(1)
    for i in range(len(reference) + 1):
        for j in range(len(query) + 1):
            if i:
                dp[i][j] = max(dp[i][j], dp[i - 1][j] * factors.deletion)
            if j:
                dp[i][j] = max(dp[i][j], dp[i][j - 1] * factors.insertion)
            if i and j:
                emitted = F(1) if reference[i - 1] == query[j - 1] else factors.substitution
                dp[i][j] = max(dp[i][j], dp[i - 1][j - 1] * emitted)
    return dp[-1][-1]


def sparse_table(dense, floor):
    return {word: [(branch, score) for branch, score in enumerate(scores) if score > floor]
            for word, scores in dense.items()}


def validate_lookup():
    generator = Random(420357)
    cases = [
        (F(1, 8), EditFactors(F(0), F(0), F(0))),
        (F(1, 8), EditFactors(F(1, 4), F(1, 8), F(1, 6))),
        (F(1, 12), EditFactors(F(1, 3), F(1, 4), F(1, 2))),
        (F(1, 16), EditFactors(F(1, 4), F(1, 2), F(0))),
    ]
    checked = 0
    for k in range(1, 5):
        for floor, factors in cases:
            for _ in range(4):
                grid = (F(0), floor, floor / 2, 2 * floor, F(1, 2), F(3, 4), F(1))
                dense = {word: [generator.choice(grid) for _ in range(3)]
                         for word in strings("AB", 1, k + 4)}
                solver = EditLookup("AB", floor, factors, sparse_table(dense, floor))
                for query in strings("AB", k, k):
                    expected = [floor] * 3
                    for word, scores in dense.items():
                        weight = full_alignment_dp(word, query, factors)
                        for branch, score in enumerate(scores):
                            expected[branch] = max(expected[branch], score * weight)
                    actual = solver.scores(query)
                    assert [actual.get(branch, floor) for branch in range(3)] == expected
                    assert all(abs(len(word) - k) <= solver.radius for word in solver.keys(query))
                    checked += 3
    return checked


def validate_stability():
    factors = EditFactors(F(1, 2), F(1, 3), F(1, 4))
    floor = F(1, 20)
    generator = Random(420358)
    dense = {word: [F(generator.randrange(21), 20) for _ in range(2)]
             for word in strings("AB", 1, 8)}
    solver = EditLookup("AB", floor, factors, sparse_table(dense, floor))
    checked = 0
    for k in range(1, 5):
        substitution_bound = max(floor, factors.substitution) ** k
        gap_bound = max(floor, factors.insertion * factors.deletion) ** (k - 1) * floor
        products = {read: solver.read_products(read, k, (0, 1))
                    for read in strings("AB", 0, 7)}
        for read in strings("AB", 0, 6):
            neighbors = []
            for i, symbol in enumerate(read):
                flip = "A" if symbol == "B" else "B"
                neighbors.append((read[:i] + flip + read[i + 1:], substitution_bound))
            for i in range(len(read) + 1):
                for symbol in "AB":
                    neighbors.append((read[:i] + symbol + read[i:], gap_bound))
            for other, bound in neighbors:
                for branch in (0, 1):
                    a = products[read][branch]
                    b = products[other][branch]
                    assert min(a, b) >= max(a, b) * bound
                    checked += 1
    return checked


def score_profiles(profiles, alphabet, lengths):
    dense = {}
    for k in lengths:
        for profile_branch, profile in enumerate(profiles):
            for i in range(len(profile) - k + 1):
                for symbols in product(*(tuple(col) for col in profile[i:i + k])):
                    score = F(1)
                    for column, symbol in zip(profile[i:i + k], symbols):
                        assert symbol in alphabet
                        score *= column[symbol]
                    scores = dense.setdefault("".join(symbols), [F(0)] * len(profiles))
                    scores[profile_branch] = max(scores[profile_branch], score)
    return dense


def gap_example():
    floor = F(3, 8) ** 10
    factors = EditFactors.channel(4, F(1, 200), F(1, 200), F(1, 100))
    first = [{letter: F(1)} for letter in "AAAAACAAAAA"]
    second = [column.copy() for column in first]
    second[0] = second[-1] = {"A": F(1, 2), "G": F(1, 2)}
    second[5] = {"A": F(1, 1000), "C": F(999, 1000)}
    dense = score_profiles((first, second), "ACGT", (9, 10, 11))
    postings = sparse_table(dense, floor)
    approximate = EditLookup("ACGT", floor, factors, postings)
    exact = EditLookup("ACGT", floor, EditFactors(F(0), F(0), F(0)), postings)
    query = "A" * 10
    exact_scores = [exact.scores(query).get(y, floor) for y in (0, 1)]
    new_scores = [approximate.scores(query).get(y, floor) for y in (0, 1)]
    key_count = len(approximate.keys(query))
    assert approximate.radius == 1 and key_count <= 85
    assert exact_scores == [floor, F(1, 2000)] and exact_scores[0] < exact_scores[1]
    assert new_scores[0] == F(1, 200) > new_scores[1]
    return {"exact_scores": list(map(str, exact_scores)), "edit_scores": list(map(str, new_scores)),
            "radius": approximate.radius, "queried_keys": key_count, "key_bound": 85}


if __name__ == "__main__":
    print(json.dumps({"dense_dp_branch_checks": validate_lookup(),
                      "read_perturbation_checks": validate_stability(),
                      "gap_example": gap_example()}, indent=2))
