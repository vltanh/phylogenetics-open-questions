"""Synthetic exhaustive and process-pool checks for graph crossover."""

from itertools import combinations, product
from math import comb
from random import Random

from crossover import (
    chain_optimum, encode_alignment, frontier_optimum, parent_blocks, potentials,
    recombine, render_alignment, summarize, vertices,
)


SUBSTITUTION = {(a, b): 2 if a == b else -3 for a, b in product("01", repeat=2)}


def direct_score(words, path, substitution, opening, extension):
    rows = render_alignment(words, path)
    total = 0
    for left, right in combinations(rows, 2):
        previous = None
        for a, b in zip(left, right):
            if a == b == "-":
                continue
            if a == "-":
                total -= extension if previous == "left" else opening
                previous = "left"
            elif b == "-":
                total -= extension if previous == "right" else opening
                previous = "right"
            else:
                total += substitution[a, b]
                previous = None
    return total


def alternatives(blocks):
    for bits in product(range(2), repeat=len(blocks)):
        yield bits, tuple(step for (_, paths), bit in zip(blocks, bits) for step in paths[bit])


def verify_family(words, parent_a, parent_b, opening, extension):
    blocks = parent_blocks(words, parent_a, parent_b)
    summaries = [summarize((part, paths, SUBSTITUTION))
                 for part, paths in blocks]
    unary, edges = potentials(summaries, opening, extension)
    best = 0 if not blocks else None
    count = 0
    for bits, path in alternatives(blocks):
        oracle = direct_score(words, path, SUBSTITUTION, opening, extension)
        reconstructed = sum(weight[bit] for weight, bit in zip(unary, bits))
        reconstructed += sum(weight[bits[i]*2+bits[j]] for (i, j), weight in edges.items())
        assert reconstructed == oracle
        best = oracle if best is None else max(best, oracle)
        count += 1

    path, score, bits, width = recombine(words, parent_a, parent_b, SUBSTITUTION, opening, extension)
    assert score == best == direct_score(words, path, SUBSTITUTION, opening, extension)
    frontier_score, _, frontier_width = frontier_optimum(unary, edges)
    assert frontier_score == score
    assert width == frontier_width
    assert vertices(path, tuple(map(len, words)))[-1] == tuple(map(len, words))
    assert encode_alignment(render_alignment(words, path)) == (words, path)
    for left, right in [(parent_a, parent_b), (parent_b, parent_a)]:
        assert score >= direct_score(words, left, SUBSTITUTION, opening, extension)
        assert score == recombine(words, left, right, SUBSTITUTION, opening, extension)[1]
    if blocks:
        bound = 1+max(comb(sum(not row for row in part), 2) for part, _ in blocks)
        assert width <= bound
    else:
        assert width == 0
    return count


def random_path(lengths, rng):
    remaining = list(lengths)
    path = []
    while any(remaining):
        active = [i for i, left in enumerate(remaining) if left and rng.choice((0, 1))]
        if not active:
            active = [rng.choice([i for i, left in enumerate(remaining) if left])]
        for i in active:
            remaining[i] -= 1
        path.append(sum(1 << i for i in active))
    return tuple(path)


def check_many_families():
    rng = Random(31122)
    count = 0
    for n in range(2, 6):
        for case in range(40):
            a, b = [], []
            lengths = [0]*n
            for _ in range(rng.randrange(1, 5)):
                block = [rng.randrange(3) for _ in range(n)]
                for i, size in enumerate(block):
                    lengths[i] += size
                a.extend(random_path(block, rng))
                b.extend(random_path(block, rng))
            words = tuple("".join(rng.choices("01", k=size)) for size in lengths)
            extension = rng.randrange(5)
            opening = extension+rng.randrange(7)
            count += verify_family(words, tuple(a), tuple(b), opening, extension)
    assert verify_family(("", "", ""), (), (), 3, 1) == 1
    return count


def check_skipped_pair():
    # Rows 0 and 1 make no progress in the middle block. Their projected gap
    # run nevertheless merges across it if different parents are used.
    words = ("00", "00", "0")
    a = (2, 1, 4, 2, 1)
    b = (1, 2, 4, 1, 2)
    blocks = parent_blocks(words, a, b)
    assert len(blocks) == 3
    summaries = [summarize((part, paths, SUBSTITUTION)) for part, paths in blocks]
    unary, edges = potentials(summaries, 5, 1)
    assert set(edges) == {(0, 2)}
    for opening, extension in ((3, 0), (9, 8), (6, 6)):
        unary, edges = potentials(summaries, opening, extension)
        for bits, path in alternatives(blocks):
            score = sum(unary[i][bit] for i, bit in enumerate(bits))
            score += sum(table[2*bits[i]+bits[j]] for (i, j), table in edges.items())
            assert score == direct_score(words, path, SUBSTITUTION, opening, extension)
    assert verify_family(words, a, b, 5, 1) == 8
    serial = recombine(words, a, b, SUBSTITUTION, 5, 1)
    parallel = recombine(words, a, b, SUBSTITUTION, 5, 1, workers=2)
    assert serial == parallel
    assert serial[1] == direct_score(words, a, SUBSTITUTION, 5, 1)+4
    assert serial[2][0] != serial[2][2]


def check_chain():
    rng = Random(922)
    for length in range(1, 17):
        unary = [(rng.randint(-9, 9), rng.randint(-9, 9)) for _ in range(length)]
        edges = {(i, i+1): tuple(rng.randint(-8, 8) for _ in range(4))
                 for i in range(length-1) if rng.randrange(2)}
        score, choices, width = chain_optimum(unary, edges)
        assert score == frontier_optimum(unary, edges)[0]
        assert score == sum(unary[i][bit] for i, bit in enumerate(choices)) + sum(
            value[2*choices[i]+choices[j]] for (i, j), value in edges.items())
        assert width <= 1

    words = ("0000000", "0011001")
    a, b = (2, 1)*7, (1, 2)*7
    assert verify_family(words, a, b, 5, 1) == 128
    serial = recombine(words, a, b, SUBSTITUTION, 5, 1)
    parallel = recombine(words, a, b, SUBSTITUTION, 5, 1, workers=2)
    assert serial == parallel
    assert serial[-1] == 1

    def reverse_schedule(function, tasks):
        returns = [function(task) for task in reversed(list(tasks))]
        return reversed(returns)

    assert serial == recombine(words, a, b, SUBSTITUTION, 5, 1, submit=reverse_schedule)


if __name__ == "__main__":
    print(f"Joint score and optimum checked on 160 random parent pairs and {check_many_families()} choices")
    check_skipped_pair()
    print("Nonadjacent gap interaction and strict improvement checked")
    check_chain()
    print("Balanced max-plus reduction and two-worker equivalence checked")
