#!/usr/bin/env python3
"""A deterministic, globally sound frequency certificate for binary MC.

Input: JSON {"sequences": [binary strings of equal length]}.
Output: a unique maximum-compatibility tree, or "uncertified".
The input may be arbitrary. A successful certificate proves optimality, but an
uncertified answer is not evidence of inconsistency or non-uniqueness.

This reference implementation uses Python integer bitsets and explicit pairwise
laminar checks. In a bit-operation model its worst-case bound is O(n*k+n^3).
"""
from __future__ import annotations

from collections import Counter
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import sys
from typing import Mapping, Sequence


@dataclass(frozen=True)
class Certificate:
    n: int
    splits: tuple[int, ...]
    minimum_selected_count: int
    maximum_other_count: int
    newick: str


def canonical(mask: int, n: int) -> int:
    """Orient a binary split so leaf 0 is outside the encoded side."""
    if mask < 0 or mask >= (1 << n):
        raise ValueError("pattern mask does not fit n leaves")
    return mask ^ ((1 << n) - 1) if mask & 1 else mask


def nontrivial(mask: int, n: int) -> bool:
    return 2 <= mask.bit_count() <= n - 2


def histogram(sequences: Sequence[str]) -> Counter[int]:
    n = len(sequences)
    if n < 4:
        raise ValueError("the certified inference problem is defined for n >= 4")
    k = len(sequences[0])
    if any(len(row) != k or set(row) - {"0", "1"} for row in sequences):
        raise ValueError("expected equally long binary sequences")
    counts: Counter[int] = Counter()
    for column in zip(*sequences):
        mask = sum((value == "1") << i for i, value in enumerate(column))
        mask = canonical(mask, n)
        if nontrivial(mask, n):
            counts[mask] += 1
    return counts


def laminar(masks: Sequence[int]) -> bool:
    return all((left & right) in (0, left, right)
               for i, left in enumerate(masks) for right in masks[i + 1:])


def newick_from_splits(n: int, splits: Sequence[int]) -> str:
    """Build the laminar hierarchy rooted adjacent to the outgroup leaf 0."""
    root = ((1 << n) - 1) ^ 1
    clusters = set(splits) | {root} | {1 << i for i in range(1, n)}
    children: dict[int, list[int]] = {mask: [] for mask in clusters}
    for mask in clusters - {root}:
        supersets = [other for other in clusters if mask != other and mask & other == mask]
        parent = min(supersets, key=int.bit_count)
        children[parent].append(mask)
    if any(len(children[mask]) != 2 for mask in clusters if mask.bit_count() > 1):
        raise AssertionError("compatible n-3 internal splits must form a binary hierarchy")

    def render(mask: int) -> str:
        if mask.bit_count() == 1:
            return str(mask.bit_length() - 1)
        return "(" + ",".join(render(child) for child in sorted(children[mask])) + ")"

    return "(0," + ",".join(render(child) for child in sorted(children[root])) + ");"


def certify_histogram(n: int, counts: Mapping[int, int]) -> Certificate | None:
    if n < 4:
        raise ValueError("expected n >= 4")
    clean: Counter[int] = Counter()
    for mask, value in counts.items():
        if not isinstance(value, int) or value < 0:
            raise ValueError("counts must be nonnegative integers")
        oriented = canonical(mask, n)
        if value and nontrivial(oriented, n):
            clean[oriented] += value
    m = n - 3
    ranked = sorted(clean, key=lambda split: (-clean[split], split))
    if len(ranked) < m:
        return None
    selected = tuple(ranked[:m])
    low = clean[selected[-1]]
    high_other = clean[ranked[m]] if len(ranked) > m else 0
    if low <= high_other or not laminar(selected):
        return None
    return Certificate(n, tuple(sorted(selected)), low, high_other,
                       newick_from_splits(n, selected))


def certify(sequences: Sequence[str]) -> Certificate | None:
    return certify_histogram(len(sequences), histogram(sequences))


def main() -> None:
    payload = json.loads(Path(sys.argv[1]).read_text() if len(sys.argv) > 1 else sys.stdin.read())
    result = certify(payload["sequences"])
    print(json.dumps({"status": "certified" if result else "uncertified",
                      "certificate": asdict(result) if result else None}, indent=2))


if __name__ == "__main__":
    main()
