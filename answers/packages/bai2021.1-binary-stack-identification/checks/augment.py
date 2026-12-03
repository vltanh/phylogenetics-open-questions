"""Recover the augmented profile of a binary orchard network's stack identification."""

import argparse
from collections import Counter
import json
from pathlib import Path


def augment(internal_profile, leaves):
    """The input must be realized by a binary orchard network."""
    if leaves < 1:
        raise ValueError("a network has at least one leaf")
    units = [tuple(int(i == j) for i in range(leaves)) for j in range(leaves)]
    rows = [tuple(row) for row in internal_profile]
    if any(len(row) != leaves or not any(row) or any(x < 0 for x in row) for row in rows):
        raise ValueError("the profile must contain nonzero nonnegative leaf-path counts")
    counts = Counter(rows + units)
    highest = max(map(sum, counts))
    roots = [row for row in counts if sum(row) == highest]
    if len(roots) != 1 or counts[roots[0]] != 1:
        raise ValueError("the root must have the unique maximum coordinate sum")

    result = []
    for row, multiplicity in sorted(counts.items()):
        if multiplicity > 1:
            result.extend(((row, 1), (row, multiplicity)))
        else:
            result.append((row, int(row != roots[0])))
    return sorted(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", type=Path)
    args = parser.parse_args()
    data = json.loads(args.profile.read_text())
    print(json.dumps(augment(data["profile"], data["leaves"]), indent=2))


if __name__ == "__main__":
    main()
