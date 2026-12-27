"""Cross-check sparse bounds and refinement against independent finite oracles."""
from fractions import Fraction
from itertools import combinations
from random import Random

from block import Block, ZERO, literal_paths, pair_maximum, refine_once


def dense_pair(a, b, rewards, cutoff):
    rows = [[ZERO] * (b + 1) for _ in range(a + 1)]
    for i in range(a + 1):
        for j in range(b + 1):
            if i and j:
                rows[i][j] = max(
                    rows[i - 1][j],
                    rows[i][j - 1],
                    rows[i - 1][j - 1] + rewards.get((i, j), ZERO),
                ) - cutoff
            elif i or j:
                rows[i][j] = -(i + j) * cutoff
    return rows[a][b]


def columns(*words):
    return tuple(frozenset(word) for word in words)


def test_pairs(rng):
    for n in range(800):
        a, b = rng.randrange(9), rng.randrange(9)
        if n % 2:
            cells = [(i, j) for i in range(1, a + 1) for j in range(1, b + 1)]
            chosen = rng.sample(cells, rng.randrange(len(cells) + 1))
        else:
            count = rng.randrange(min(a, b) + 1)
            chosen = zip(sorted(rng.sample(range(1, a + 1), count)),
                         sorted(rng.sample(range(1, b + 1), count)))
        rewards = {cell: Fraction(rng.randrange(1, 5), 4) for cell in chosen}
        cutoff = Fraction(rng.randrange(9), 8)
        assert pair_maximum((a, b), rewards, cutoff) == dense_pair(a, b, rewards, cutoff)
    print("800 exact sparse/dense pair comparisons")


def random_block(rng):
    lengths = (rng.randrange(1, 4), rng.randrange(3), rng.randrange(3))
    pairs = tuple(combinations(range(3), 2))
    weights = {pair: Fraction(rng.randrange(1, 5), 4) for pair in pairs}
    rewards = {}
    for i, j in pairs:
        cells = [(p, q) for p in range(1, lengths[i] + 1)
                 for q in range(1, lengths[j] + 1)]
        rewards[i, j] = {cell: Fraction(rng.randrange(1, 5), 4)
                         for cell in rng.sample(cells, rng.randrange(len(cells) + 1))}
    paths = list(literal_paths(lengths))
    return Block(lengths, weights, rewards, rng.choice(paths)), paths


def test_multirow(rng):
    bound_cases = path_cases = permanent_cases = 0
    for _ in range(180):
        block, paths = random_block(rng)
        for common in (False, True):
            baseline = block.totals(block.current, common)
            totals = [block.totals(path, common) for path in paths]
            path_cases += len(totals)
            min_q = block.min_denominator(common)
            for trial in totals:
                assert trial.denominator >= min_q
                assert ZERO <= trial.numerator <= trial.denominator
            for k in range(9):
                cutoff = Fraction(k, 8)
                top = max(trial.residual(cutoff) for trial in totals)
                assert top <= block.upper(cutoff, common)
                bound_cases += 1
            cutoff = Fraction(3, 8)
            if block.permanent(cutoff, common):
                permanent_cases += 1
                for k in range(3, 9):
                    x = Fraction(k, 8)
                    assert all(trial.residual(x) <= baseline.residual(x) for trial in totals)
    print(f"{bound_cases} multirow bounds over {path_cases} complete path scores, "
          f"{permanent_cases} fixtures with permanent certificates")


def test_edge_cases():
    pair = (0, 1)
    block = Block((4, 4), {pair: Fraction(1)}, {pair: {(1, 3): 1}},
                  columns([1], [1], [0, 1], [0, 1], [0], [0]))
    for common in (False, True):
        before = block.totals(block.current, common)
        assert block.upper(Fraction(1, 4), common) == before.residual(Fraction(1, 4))
        assert block.upper(Fraction(3, 4), common) > before.residual(Fraction(3, 4))
        assert not block.permanent(Fraction(1, 4), common)

    weights = {pair: Fraction(1) for pair in combinations(range(3), 2)}
    block = Block((2, 2, 2), weights,
                  {(0, 1): {(1, 1): 1}, (1, 2): {(1, 1): 1}, (0, 2): {(1, 2): 1}},
                  columns([0, 1, 2], [0, 1, 2]))
    assert block.upper(ZERO) == 3
    assert max(block.totals(p).numerator for p in literal_paths(block.lengths)) == 2


def test_sweeps(rng):
    for _ in range(36):
        inputs = [random_block(rng) for _ in range(4)]
        blocks = [block for block, _ in inputs]

        def oracle(index, _block):
            return inputs[index][1]

        for common in (False, True):
            screened = refine_once(blocks, oracle, common)
            full = refine_once(blocks, oracle, common, screened=False)
            assert screened[0] == full[0]
            assert screened[2] <= full[2] and screened[3] <= full[3]
    print("72 best single-refinement comparisons with full sweeps")

    weights = {pair: Fraction(1) for pair in combinations(range(3), 2)}
    zero = Block((2, 2, 2), weights, {}, columns([0, 1, 2], [0, 1, 2]))
    target = Block((2, 2, 2), weights, {pair: {(1, 1): 1, (2, 2): 1} for pair in weights},
                   columns([0, 1, 2], [0], [1, 2]))
    blocks = [zero] * 199 + [target]
    for common in (False, True):
        def fixture(_index, block):
            return literal_paths(block.lengths)

        assert zero.permanent(ZERO, common)
        assert zero.totals(zero.current, common).ratio < target.totals(target.current, common).ratio
        screened = refine_once(blocks, fixture, common)
        full = refine_once(blocks, fixture, common, screened=False)
        assert screened[0] == full[0] == Fraction(1, 200)
        assert screened[1][0] == full[1][0] == 199
        assert screened[2] == 1 and full[2] == 200
        print(f"{'common' if common else 'projection'} fixture: oracle calls "
              f"{full[2]} -> {screened[2]}, paths {full[3]} -> {screened[3]}")


if __name__ == "__main__":
    rng = Random(20261203)
    test_pairs(rng)
    test_multirow(rng)
    test_edge_cases()
    test_sweeps(rng)
