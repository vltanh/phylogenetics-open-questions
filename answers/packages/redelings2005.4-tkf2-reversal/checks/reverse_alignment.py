#!/usr/bin/env python3
"""Linear-time TKF2 alignment reversal; no hidden fragment boundaries are required.

Input JSON: {"upper": "A--CG", "lower": "ATGC-"}.
Gap symbols are '-'. A column cannot contain two gaps.
The function also accepts arbitrary token sequences when called from Python.
"""
import argparse
import json
from pathlib import Path


def profile(columns):
    return ''.join('I' if x is None else 'D' if y is None else 'M' for x, y in columns)


def reverse(columns):
    """Swap rows, preserving their order and homology, with the required gap interleaving."""
    result = []
    gap = []

    def flush():
        if not gap:
            return
        upper = iter(y for _, y in gap if y is not None)
        lower = iter(x for x, _ in gap if x is not None)
        # Reverse the shape, but read each opposite row in its original order.
        for x, y in reversed(gap):
            result.append((next(upper), None) if x is None else (None, next(lower)))
        gap.clear()

    for x, y in columns:
        if x is None and y is None:
            raise ValueError('A column cannot contain two gaps.')
        if x is not None and y is not None:
            flush()
            result.append((y, x))
        else:
            gap.append((x, y))
    flush()
    return result


def rows(columns):
    return ([x for x, _ in columns if x is not None],
            [y for _, y in columns if y is not None])


def homology(columns):
    result = []
    i = j = 0
    for x, y in columns:
        if x is not None and y is not None:
            result.append((i, j))
        i += x is not None
        j += y is not None
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    x, y = data['upper'], data['lower']
    if len(x) != len(y):
        raise ValueError('The two gapped rows must have equal lengths.')
    columns = [(None if a == '-' else a, None if b == '-' else b) for a, b in zip(x, y)]
    out = reverse(columns)
    print(json.dumps({
        'upper': ''.join('-' if a is None else a for a, _ in out),
        'lower': ''.join('-' if b is None else b for _, b in out),
        'profile': profile(out),
        'homology': homology(out),
        'involution_checked': reverse(out) == columns,
    }, indent=2))


if __name__ == '__main__':
    main()
