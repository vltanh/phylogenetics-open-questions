"""Exact ordered-column, cut-mass and relabeling checks on positional examples."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial

from verify import incidence, partitions


def alignments(lengths, consumed=None):
    """Advance a nonempty subset of unfinished rows by one position."""
    if consumed is None:
        consumed = (0,) * len(lengths)
    active = [i for i, (done, length) in enumerate(zip(consumed, lengths, strict=True)) if done < length]
    if not active:
        yield ()
        return
    for width in range(1, len(active) + 1):
        for chosen in combinations(active, width):
            column = tuple((i, consumed[i]) for i in chosen)
            later = tuple(done + (i in chosen) for i, done in enumerate(consumed))
            for rest in alignments(lengths, later):
                yield (column,) + rest


def project(alignment, selected):
    label_at = {pair: column_index for column_index, column in enumerate(alignment) for pair in column}
    blocks = {}
    for selected_index, position in enumerate(selected):
        blocks.setdefault(label_at[position], []).append(selected_index)
    return tuple(sorted(tuple(block) for block in blocks.values()))


def check_ordered_projection():
    for lengths in ((1, 1, 1), (2, 2, 1), (2, 0, 2, 1), (2, 1, 1, 1)):
        complete = list(alignments(lengths))
        for selection in product(*(range(-1, length) for length in lengths)):
            selected = tuple((row, i) for row, i in enumerate(selection) if i >= 0)
            observed = {project(a, selected) for a in complete}
            expected = set(partitions(len(selected)))
            assert observed == expected


def unordered_cut(size, block):
    other = tuple(i for i in range(size) if i not in block)
    return tuple(sorted((block, other)))


def separation(size, law):
    weighted_vectors = [(incidence(size, part), p) for part, p in law.items()]
    return tuple(sum(p * (1 - vector[edge]) for vector, p in weighted_vectors)
                 for edge in range(comb(size, 2)))


def check_cut_interpolation():
    size = 5
    for part in partitions(size):
        if len(part) <= 1:
            continue
        one = (tuple(range(size)),)
        for failure in (F(1, 11), F(4, 5), F(1)):
            current = Counter({part: failure})
            complete = current + Counter({one: 1 - failure})
            cuts = Counter()
            for block in part:
                cuts[unordered_cut(size, block)] += failure / 2
            assert separation(size, cuts) == separation(size, complete)
            bound = cuts.total()
            if bound <= 1:
                answer = cuts + Counter({one: 1 - bound})
            else:
                fraction = (1 - failure) / (bound - failure)
                answer = Counter({q: (1 - fraction) * p for q, p in current.items()})
                for q, p in cuts.items():
                    answer[q] += fraction * p
            assert answer.total() == 1
            assert separation(size, answer) == separation(size, complete)
            assert answer[one] == max(0, 1 - bound)


def relabeled_count_laws(n):
    result = {}
    for part in partitions(n):
        count = sum(comb(len(block), 2) for block in part)
        if count in result:
            continue
        relabeled = Counter(tuple(sorted(tuple(sorted(perm[i] for i in block)) for block in part))
                            for perm in permutations(range(n)))
        law = {a: F(weight, factorial(n)) for a, weight in relabeled.items()}
        assert sum(law.values()) == 1
        for coordinate in range(comb(n, 2)):
            actual = sum(p * incidence(n, a)[coordinate] for a, p in law.items())
            assert actual == F(count, comb(n, 2))
        result[count] = law
    return result


def check_relabeling():
    for n in range(2, 6):
        laws = relabeled_count_laws(n)
        for cut in range(1, comb(n, 2) + 1):
            for count, law in laws.items():
                actual = sum(p for q, p in law.items() if sum(incidence(n, q)) >= cut)
                assert actual == (count >= cut)


if __name__ == '__main__':
    check_ordered_projection()
    check_cut_interpolation()
    check_relabeling()
    print('Ordered alignment lifts, exact cut interpolation and uniform relabeling passed.')
