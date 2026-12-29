"""Exact Fitch support counts. Run without arguments for the independent checks."""
from __future__ import annotations

import argparse


def odd_count(states: int, height: int) -> int:
    p = (states + 1) // 2
    block, offset = divmod(height, p)
    return (((p + offset) << block) + p - 1) // p


def next_value(values: list[int], states: int) -> int:
    h = len(values)
    return min(values[max(0, h - i)] + values[max(0, h - (states + 1 - i))]
               for i in range(1, (states + 1) // 2 + 1))


def even_certificate(states: int) -> tuple[list[int], list[int]]:
    """Full exception list in the defined range h >= p+1, proved by a run of r hits."""
    if states < 2 or states % 2:
        raise ValueError("an even alphabet of size at least two is required")
    p = states // 2
    values, exceptions, consecutive = [1], [], 0
    while consecutive < states:
        h = len(values)
        values.append(next_value(values, states))
        if h < p + 1:
            continue
        if values[h] == values[h - p] + values[h - p - 1]:
            consecutive += 1
        else:
            exceptions.append(h)
            consecutive = 0
    return values, exceptions


def literal_checks(states: int, heights: int) -> None:
    """Enumerate labeled root messages with their costs, including absent target states."""
    table = {1 << i: int(i == 0) for i in range(states)}
    values = [1]
    for h in range(heights + 1):
        for mask, observed in table.items():
            effective = max(0, h + 1 - mask.bit_count())
            expected = values[effective] if mask & 1 else 0
            assert observed == expected, (states, h, mask, observed, expected)
        assert len(table) == sum(mask.bit_count() <= 2**h for mask in range(1, 2**states))
        if h == heights:
            break
        items = list(table.items())
        updated = {}
        for idx, (left, a) in enumerate(items):
            for right, b in items[idx:]:
                result = (left & right) or (left | right)
                cost = a + b
                if result not in updated or cost < updated[result]:
                    updated[result] = cost
        table = updated
        values.append(next_value(values, states))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--even", type=int, help="print all exceptions for an even alphabet")
    args = parser.parse_args()
    if args.even is not None:
        values, exceptions = even_certificate(args.even)
        print(f"r={args.even}, checked through height {len(values)-1}, exceptions={exceptions}")
        return
    for states in range(2, 11):
        literal_checks(states, 16)
    for p in range(1, 65):
        values = [1]
        for h in range(1, 20*p + 1):
            values.append(next_value(values, 2*p-1))
            assert values[h] == odd_count(2*p-1, h)
    for r in (2, 4, 6, 8, 10, 12, 20, 64):
        values, ex = even_certificate(r)
        print(f"r={r:2d}, final checked height={len(values)-1:3d}, exceptions={ex}")
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
