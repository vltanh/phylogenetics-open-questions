#!/usr/bin/env python3
"""Exact two-rooted-caterpillar hybridization value and optimal AAF certificate.

Input JSON: {"first": [taxa in root-to-tip order], "second": [...]}.
The last two entries in each order are the unordered bottom cherry.
No third-party dependencies. O(n log n) word operations, O(n) storage.
"""
from __future__ import annotations

import argparse
import bisect
import json
from pathlib import Path


def solve(first, second):
    if len(first) != len(set(first)) or len(second) != len(set(second)):
        raise ValueError("Each taxon must occur exactly once in each input.")
    if set(first) != set(second) or not first:
        raise ValueError("The two nonempty taxon sets must coincide.")
    n = len(first)
    if n <= 2:
        chosen = list(first)
    else:
        rank = {x: i for i, x in enumerate(second)}
        permutation = [rank[x] for x in first]
        # For each position, retain the two largest later ranks and their indices.
        later = [None] * n
        largest = []
        for i in range(n - 1, -1, -1):
            if len(largest) == 2:
                later[i] = tuple(largest)
            largest.append((permutation[i], i))
            largest.sort(reverse=True)
            del largest[2:]

        # Standard patience-sorting implementation of LIS ending at each point.
        tails, tail_indices = [], []
        predecessors = [-1] * n
        best_length, best_end, best_tips = 0, -1, None
        for i, value in enumerate(permutation):
            length = bisect.bisect_left(tails, value)
            if length:
                predecessors[i] = tail_indices[length - 1]
            if length == len(tails):
                tails.append(value)
                tail_indices.append(i)
            else:
                tails[length] = value
                tail_indices[length] = i
            tips = later[i]
            if tips is not None and tips[1][0] > value and length + 1 > best_length:
                best_length, best_end, best_tips = length + 1, i, tips
        if best_end < 0:
            chosen = list(first[-2:])
        else:
            prefix = []
            while best_end >= 0:
                prefix.append(first[best_end])
                best_end = predecessors[best_end]
            prefix.reverse()
            tip_indices = sorted(t[1] for t in best_tips)
            chosen = prefix + [first[j] for j in tip_indices]
    chosen_set = set(chosen)
    omitted = [x for x in first if x not in chosen_set]
    return {
        "status": "Claimed",
        "taxa": n,
        "maximum_agreement_subtree_size": len(chosen),
        "minimum_hybridization_number": len(omitted),
        "minimum_tree_child_hybridization_number": len(omitted),
        "agreement_subtree_order": chosen,
        "optimal_acyclic_agreement_forest": {
            "root_component_taxa": chosen,
            "root_marker_in_root_component": True,
            "singleton_components": omitted,
            "component_count_including_root": len(omitted) + 1,
        },
        "convention": "Orders run from root to bottom cherry; the last two labels are unordered.",
        "network_output": "The optimal forest is a certificate for the standard polynomial AAF-to-tree-child-network construction; this program does not emit a network graph.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    print(json.dumps(solve(data["first"], data["second"]), indent=2))


if __name__ == "__main__":
    main()
