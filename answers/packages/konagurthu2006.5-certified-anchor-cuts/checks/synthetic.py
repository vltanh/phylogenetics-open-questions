"""Synthetic instances for the safe divide-and-conquer wrapper."""

from anchor_cuts import anchor_candidates, solve
from quasi_affine_core import Instance


def singleton_motif():
    """One forced column where the avoid-only graph minimum cut is too weak."""
    costs = ((0, 0, 24, 19), (0, 0, 0, 19), (24, 0, 0, 19), (19, 19, 19, 0))
    n = len(costs)
    return Instance(tuple("A" for _ in range(n)), [[9] * n for _ in range(n)],
                    [[1] * n for _ in range(n)], lambda i, j, a, b: costs[i][j])


def padded_conflict(padding):
    motif = ("BCBCA", "CCCCC", "BCCBC", "BCBCA")
    rows = tuple("X" * padding + block + "Y" * padding for block in motif)
    n = len(rows)
    return Instance(rows, [[3] * n for _ in rows], [[1] * n for _ in rows],
                    lambda i, j, a, b: 0 if a == b else 4)


def main():
    motif = singleton_motif()
    anchor, = anchor_candidates(motif, (15,))
    print(f"joint-loss motif {anchor}")
    data = padded_conflict(30)
    result = solve(data, (15,) * 65)
    print(f"four rows of length 65, cost {result.cost}, {len(result.certificates)} anchors")
    print(f"{result.block_volume} full-dimensional coordinates after cuts versus {66 ** 4} before")


if __name__ == "__main__":
    main()
