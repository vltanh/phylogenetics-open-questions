"""Encode a regular exact-cover instance as a binary weighted star-guide instance."""

import argparse
import json
from collections import Counter
from pathlib import Path


def instance(data, zero=False):
    """Use consecutive zero-based element indices and a separate index per triple."""
    if not isinstance(data, dict):
        raise TypeError("Expected a JSON object with r and triples")
    r, triples = data.get("r"), data.get("triples")
    if type(r) is not int or r < 3:
        raise ValueError("The number of leaves per block must be an integer at least 3")
    if (
        not isinstance(triples, list)
        or not triples
        or any(
            not isinstance(t, list)
            or len(t) != 3
            or any(type(i) is not int for i in t)
            or len(set(t)) != 3
            for t in triples
        )
    ):
        raise ValueError("Use a nonempty list of triples of distinct integer indices")
    m = len(triples)
    if Counter(i for t in triples for i in t) != Counter({i: 3 for i in range(m)}):
        raise ValueError(
            "Each element from 0 to len(triples) minus 1 must occur exactly three times"
        )
    # In each layer, indices below m refer to the original elements.
    per_layer = m * (r - 2)
    u = r * per_layer

    def fresh(i, j, d):
        return i * per_layer + m + j * (r - 3) + d

    sets = [
        [i * per_layer + x for x in triple] + [fresh(i, j, d) for d in range(r - 3)]
        for i in range(r)
        for j, triple in enumerate(triples)
    ]
    sets.extend(
        [fresh(i, j, d) for i in range(r)] for j in range(m) for d in range(r - 3)
    )
    incident = [[] for _ in range(u)]
    for j, S in enumerate(sets):
        for x in S:
            incident[x].append(j)
    n = u + len(sets) + u * (r + 1)

    def word(x, j):
        row = ["0"] * (2 * n)
        row[2 * x] = row[2 * (u + j)] = "1"
        return "".join(row)

    # The anchored center connects element 0 in layer 0 to triple 0 in layer 1.
    words = ["0" * (2 * n) if zero else word(0, m)]
    for x, links in enumerate(incident):
        start = len(sets) + (r + 1) * x
        for j in links + list(range(start, start + r + 1 - len(links))):
            words.append(word(x, j))
    leaves = len(words) - 1
    weight = leaves - r + 1
    spokes = 2 * leaves if zero else 4 * leaves - 2 * (2 * r + 1)
    threshold = 2 * weight * spokes + 2 * leaves * (r - 1)
    return {
        "ell": r + 1,
        "gap": 1,
        "substitution": 1,
        "doubled_threshold": threshold,
        "words": words,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--zero", action="store_true", help="use the all-zero center")
    args = parser.parse_args()
    try:
        out = instance(json.loads(args.input.read_text()), args.zero)
    except (TypeError, ValueError, OSError) as err:
        parser.error(str(err))
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
