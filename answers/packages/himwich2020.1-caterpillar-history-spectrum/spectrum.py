"""Exact inverse spectrum for rooted caterpillar coalescent histories."""

import argparse
from collections import Counter
from math import factorial


def taxon_threshold(shape):
    return max((width + i + 2 for i, width in enumerate(shape)), default=2)


def subshape_count(shape, cap=None):
    """Suffix DP, indexed by the maximum length allowed for its first row."""
    totals = [1]
    for width in reversed(shape):
        row = []
        running = 0
        for length in range(width + 1):
            running += totals[min(length, len(totals) - 1)]
            if cap is not None:
                running = min(running, cap + 1)
            row.append(running)
        totals = row
    return totals[-1]


def small_shapes(limit):
    """Enumerate candidate diagrams by positive corner widths and heights."""
    if limit < 1:
        return

    def visit(shape, weight, area):
        yield shape
        allowance = limit // weight
        # Prepend a plateau of height b and width a more than the old width.
        old_width = shape[0] if shape else 0
        for a in range(1, min(allowance - 1, limit - 1 - area - old_width) + 1):
            width = old_width + a
            b = 1
            box = a + 1
            while weight * box <= limit and area + b * width < limit:
                yield from visit((width,) * b + shape, weight * box, area + b * width)
                b += 1
                box = box * (a + b) // b

    yield from visit((), 1, 0)


def inverse_spectrum(limit):
    """For each t≤limit return its least taxon count and a witnessing diagram."""
    answer = {}
    for shape in small_shapes(limit):
        count = subshape_count(shape, limit)
        if count <= limit:
            threshold = taxon_threshold(shape)
            if count not in answer or threshold < answer[count][0]:
                answer[count] = (threshold, shape)
    return answer


def witness(n, shape):
    """Gene order for the species order 0,...,n-1, with taxon 0 in the cherry."""
    if n < taxon_threshold(shape):
        raise ValueError("too few taxa for this shape")
    gene = [0]
    used = {0}
    for i in range(n - 1):
        bound = n - 1 - (shape[i] if i < len(shape) else 0)
        tip = bound if bound not in used else next(x for x in range(bound + 1) if x not in used)
        gene.append(tip)
        used.add(tip)
    return tuple(gene)


def multiplicity(n, shape):
    """Number of labelled gene caterpillars inducing the diagram at a fixed species tree."""
    if n < taxon_threshold(shape):
        return 0
    if not shape:
        return factorial(n - 1)
    h = len(shape)
    result = (n - 1 - shape[0]) * factorial(n - h - 2)
    for i in range(1, h):
        if shape[i] == shape[i - 1]:
            result *= n - 1 - i - shape[i]
    return result


def fixed_spectrum(n):
    """Every count and its multiplicity, using the staircase at this particular n."""
    if n < 2:
        raise ValueError("at least two taxa are required")
    spectrum = Counter()

    def visit(shape, width):
        spectrum[subshape_count(shape)] += multiplicity(n, shape)
        for next_width in range(1, min(width, n - 2 - len(shape)) + 1):
            visit(shape + (next_width,), next_width)

    visit((), n - 2)
    return spectrum


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    args = parser.add_mutually_exclusive_group(required=True)
    args.add_argument("--through", type=int, metavar="T", help="least taxon counts for 1,...,T")
    args.add_argument("--taxa", type=int, metavar="N", help="fixed-species-tree multiplicities")
    options = parser.parse_args()
    if options.through is not None:
        if options.through < 1:
            parser.error("T must be positive")
        for t, (n, shape) in sorted(inverse_spectrum(options.through).items()):
            print(t, n, witness(n, shape), sep="\t")
    else:
        for t, count in sorted(fixed_spectrum(options.taxa).items()):
            print(t, count, sep="\t")
