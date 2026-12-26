#!/usr/bin/env python3
"""Independent minimization over the complete block grammar by leaf count.

Every internal node has at least two children.  The DP separates cycle roots
from other roots and optimizes ordered compositions of the leaf count, rather
than using the closed formula, the linear counting identities, or the seeds.
This is a reproducibility check, not a substitute for the Lean proof.
"""

from argparse import ArgumentParser
from functools import cache

INF = 10**12


@cache
def best(leaves: int, cycle_root: bool) -> int:
    """Minimum structural deficit among all blocks with this root type."""
    if leaves < 1:
        return INF
    if not cycle_root:
        if leaves == 1:
            return 0
        return min(
            1 + min(best(a, False), best(a, True))
            + min(best(leaves - a, False), best(leaves - a, True))
            for a in range(1, leaves)
        )
    if leaves == 1:
        return INF
    return min(
        forest(leaves, children)
        + (1 if children == 2 else 2 * max(0, children - 4))
        for children in range(2, leaves + 1)
    )


@cache
def forest(leaves: int, children: int) -> int:
    """Minimum sum of child deficits, charging two for each cycle child."""
    if children == 1:
        return min(best(leaves, False), 2 + best(leaves, True))
    if leaves < children:
        return INF
    return min(
        forest(a, 1) + forest(leaves - a, children - 1)
        for a in range(1, leaves - children + 2)
    )


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-taxa", type=int, default=100)
    args = parser.parse_args()
    assert args.max_taxa >= 4
    assert min(best(2, False), best(2, True)) == 1
    rows = []
    for n in range(4, args.max_taxa + 1):
        delta = min(best(n - 1, False), best(n - 1, True))
        expected = (n + 1) // 7
        assert delta == expected, (n, delta, expected)
        if n <= 20:
            rows.append((n, delta, 4 * n - 10 - delta))
    print(f"PASS: independent complete-grammar DP for all 3 <= n <= {args.max_taxa}")
    print("n\tminimum deficit\tmaximum score")
    print("3\t1\t1")
    for row in rows:
        print("\t".join(map(str, row)))
    print("This finite check is supplementary; the Lean theorem proves every n >= 4.")


if __name__ == "__main__":
    main()
