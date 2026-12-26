"""Compare closed-form family weights and marked-path recursions on synthetic stars."""

from fractions import Fraction
from itertools import product
from math import prod

from verify import BACKGROUND, params, substitute


RHO = Fraction(1, 2)


def all_paths(words):
    if not any(words):
        yield ()
        return
    available = tuple(i for i, word in enumerate(words) if word)
    for mark in ('survivor', 'newborn'):
        for bits in range(1, 1 << len(available)):
            mask = frozenset(i for j, i in enumerate(available) if bits >> j & 1)
            column = (mark, {i: words[i][0] for i in mask})
            suffix = tuple(word[1:] if i in mask else word for i, word in enumerate(words))
            for later in all_paths(suffix):
                yield (column, *later)


def family_weight(block, times, *, immortal):
    if immortal and any(mark == 'survivor' for mark, _ in block):
        return Fraction(0)
    relatives = [leaf for mark, leaf in block if mark == 'survivor']
    if relatives and (len(relatives) != 1 or block[0][0] != 'survivor'):
        return Fraction(0)
    if not immortal and not block:
        return Fraction(0)
    survivors = relatives[0] if relatives else {}
    runs = [leaf for mark, leaf in block if mark == 'newborn']
    if any(not new.keys() <= old.keys() for old, new in zip(runs, runs[1:])):
        return Fraction(0)
    masses = []
    for i, u in enumerate(times):
        theta, delta, sigma, kappa = params(u)
        born = [column[i] for column in runs if i in column]
        base, excess = (
            (Fraction(1), len(born)) if immortal else
            (sigma, len(born)) if i in survivors else
            (kappa, len(born) - 1) if born else
            (delta, -1)
        )
        masses.append(base if excess < 0 else
                      base * (1 - theta) * theta**excess * prod(BACKGROUND[a] for a in born))
    emission = sum(BACKGROUND[a] * prod(substitute(times[i], a, b)
                                        for i, b in survivors.items())
                   for a in range(len(BACKGROUND)))
    return prod(masses) * emission


def family_sum(path, times):
    """Sum visible block partitions and all placements of invisible mortal families."""
    gap = 1 / (1 - RHO * prod(params(u)[1] for u in times))

    def mortal(blocks):
        if not blocks:
            return gap
        return gap * RHO * sum(
            family_weight(blocks[:j], times, immortal=False) * mortal(blocks[j:])
            for j in range(1, len(blocks) + 1)
        )

    return (1 - RHO) * sum(family_weight(path[:j], times, immortal=True) * mortal(path[j:])
                           for j in range(len(path) + 1))


def marked_recursion(path, times):
    gap = 1 / (1 - RHO * prod(params(u)[1] for u in times))
    mass = (1 - RHO) * prod(1 - params(u)[0] for u in times)
    prev, previous = 'immortal', frozenset(range(len(times)))
    for mark, column in path:
        mask = column.keys()
        extinct = prod(params(u)[1] for i, u in enumerate(times) if i not in mask)
        if mark == 'survivor':
            birth = RHO * gap * extinct * prod(params(times[i])[2] * (1 - params(times[i])[0])
                                               for i in mask)
            emission = sum(BACKGROUND[a] * prod(substitute(times[i], a, b) for i, b in column.items())
                           for a in range(len(BACKGROUND)))
            mass *= birth * emission
        else:
            birth = RHO * gap * extinct * prod(params(times[i])[3] * (1 - params(times[i])[0])
                                               for i in mask)
            same = Fraction(0)
            if prev == 'survivor':
                same = prod(params(times[i])[0] for i in mask & previous)
                for i in mask - previous:
                    theta, delta, _, kappa = params(times[i])
                    same *= kappa * (1 - theta) / delta
            elif mask <= previous:
                same = prod(params(times[i])[0] for i in mask)
            mass *= (birth + same) * prod(BACKGROUND[b] for b in column.values())
        previous, prev = frozenset(mask), mark
    return mass * gap


if __name__ == '__main__':
    rates = (Fraction(1, 2), Fraction(1, 3), Fraction(2, 3), Fraction(3, 4))
    for words in ((), ((),), ((0,), (1,)), ((0,), (), (1, 0)), ((1,), (0,), (0,), (1,))):
        times = rates[:len(words)]
        for path in all_paths(words):
            assert family_sum(path, times) == marked_recursion(path, times)
    print('Independent block weights agree with marked state-path recursion.')
