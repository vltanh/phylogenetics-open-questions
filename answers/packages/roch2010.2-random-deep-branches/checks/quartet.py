"""Choose a quartet split from raw Hamming counts and four known clades."""

from itertools import combinations


SPLITS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def infer_quartet(counts, clades, sites, letters=4):
    if len(clades) != 4 or any(not leaves for leaves in clades):
        raise ValueError("Expected four nonempty clades")
    if sites < 1 or letters < 2:
        raise ValueError("Expected at least one site and two states")
    sums = {
        (i, j): sum((letters - 1) * sites - letters * counts[u][v]
                    for u in clades[i] for v in clades[j])
        for i, j in combinations(range(4), 2)
    }
    return max(SPLITS, key=lambda split: sums[split[0]] * sums[split[1]])
