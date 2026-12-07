"""Enumerate finite proposal tapes and test real alignment proposals and workers."""
from argparse import ArgumentParser
from itertools import product
from random import Random
from statistics import median
from time import perf_counter

from ordered_ga import (commit_batches, cross, fitness, mutate, one_generation,
                        profile_alignment, search, serial_reference, symbol_score)


def make_parents(rows, sites, count, seed):
    rng = Random(seed)
    sequences = [tuple(''.join(rng.choices('ABCD', k=sites)) for _ in range(8))
                 for _ in range(rows)]
    result = []
    for _ in range(count):
        aligned = [''] * rows
        for block in range(8):
            width = sites + sites // 5
            for row in range(rows):
                advance = iter(sequences[row][block])
                positions = set(rng.sample(range(width), sites))
                aligned[row] += ''.join(next(advance) if col in positions else '-'
                                        for col in range(width))
        result.append(tuple(''.join(col) for col in zip(*[c for c in zip(*aligned)
                            if any(x != '-' for x in c)])))
    return tuple(result)


def check_tapes():
    assert commit_batches(iter(('z',)), 1, 2, 2, lambda _: ('z', 'a')).children == ('z', 'a')
    assert serial_reference(iter(('z',)), 1, ('z', 'a')) == (('z', 'a'), 2)
    count = 0
    for length in range(7):
        for tape in product((None, 'a', 'b', 'z'), repeat=length):
            for elites in ((), ('z',)):
                for quota in range(4):
                    expected, consumed = serial_reference(elites, quota, tape)
                    for batch in (1, 2, 3, 5, 11):
                        actual = commit_batches(elites, quota, length, batch,
                                                lambda ids: (tape[i] for i in ids))
                        assert (actual.children, actual.consumed) == (expected, consumed)
                        assert consumed <= actual.evaluated <= min(length, consumed + batch - 1)
                        count += 1
    return count


def check_profile():
    def exhaustive(a, b, i=0, j=0):
        if i == len(a) and j == len(b):
            return 0
        choices = []
        if i < len(a):
            choices.append(symbol_score(a[i], '-') + exhaustive(a, b, i + 1, j))
        if j < len(b):
            choices.append(symbol_score('-', b[j]) + exhaustive(a, b, i, j + 1))
        if i < len(a) and j < len(b):
            choices.append(symbol_score(a[i], b[j]) + exhaustive(a, b, i + 1, j + 1))
        return max(choices)

    sequences = [''.join(seq) for n in range(1, 5) for seq in product('AB', repeat=n)]
    for a, b in product(sequences, repeat=2):
        result = profile_alignment(tuple((x,) for x in a), tuple((y,) for y in b))
        assert sum(symbol_score(*col) for col in result) == exhaustive(a, b)
    return len(sequences) ** 2


def check_workers():
    count = 0
    for seed in range(6):
        parents = make_parents(4, 4, 15, seed)
        raw = tuple(row.replace('-', '') for row in parents[0])
        rng = Random(seed)
        for a, b in zip(parents, parents[1:]):
            for child in (*cross(a, b, 1, rng), *cross(a, b, 2, rng), mutate(a, rng)):
                assert tuple(row.replace('-', '') for row in child) == raw
                assert not any(all(ch == '-' for ch in col) for col in zip(*child))
        baseline = search(parents, seed, 3, 300, 1, 1, patience=2)
        assert len(baseline) >= 2
        for batch, workers in ((2, 1), (3, 2), (7, 3), (20, 4)):
            trace = search(parents, seed, 3, 300, batch, workers, patience=2)
            assert [(g.children, g.consumed) for g in trace] == [
                (g.children, g.consumed) for g in baseline]
            assert all(g.evaluated - g.consumed < batch for g in trace)
            count += len(trace)
        assert all(len(g.children) == len(parents) for g in baseline)
        assert all(max(map(fitness, a.children)) <= max(map(fitness, b.children))
                   for a, b in zip(baseline, baseline[1:]))
    return count


def benchmark():
    parents = make_parents(24, 25, 96, 7)
    expected = None
    for workers, batch in ((1, 1), (1, 24), (2, 24), (4, 24), (8, 24)):
        times = []
        for _ in range(3):
            start = perf_counter()
            actual = one_generation(parents, 5, 0, 500, batch, workers)
            times.append(perf_counter() - start)
            if expected is None:
                expected = actual
            assert (actual.children, actual.consumed) == (expected.children, expected.consumed)
            assert actual.consumed <= actual.evaluated <= actual.consumed + batch - 1
        assert len(actual.children) == len(parents)
        print(f'{workers} workers, batch {batch}, seconds {times}, median {median(times):.4f}; '
              f'{len(actual.children)} in population, {actual.consumed} consumed, '
              f'{actual.evaluated} evaluated', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--benchmark', action='store_true')
    args = parser.parse_args()
    if args.benchmark:
        benchmark()
    else:
        print(f'{check_tapes()} exact ordered scans, '
              f'{check_profile()} profile optima, {check_workers()} generation matches')
