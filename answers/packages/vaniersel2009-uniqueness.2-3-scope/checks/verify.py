"""Compare unit-weight optima and returned graph displays against switchings."""

from itertools import combinations
from pathlib import Path
from random import Random
import sys


def verify(optimizer_checks):
    sys.path.insert(0, str(optimizer_checks))
    from exact import histogram
    from graphs import switched_mask
    from optimize import optimize
    from verify import terms as triplet_terms

    rng = Random(837)
    for n in (3, 4, 5):
        profiles = histogram(n, "reduced")
        bits = 3 * len(tuple(combinations(range(n), 3)))
        inputs = range(1 << bits) if n < 5 else [
            sum(1 << i for i in range(bits) if rng.random() < density)
            for density in (0, 0.1, 0.5, 0.9, 1)
            for _ in range(24)
        ]
        for observed in inputs:
            observations = [
                triplet for i, triplet in enumerate(triplet_terms(n, [1] * bits))
                if observed & (1 << i)
            ]
            expected = max((observed & profile).bit_count() for profile in profiles)
            score, (root, edges) = optimize(range(n), 1, observations)
            displayed = switched_mask(n, root, edges)
            assert displayed in profiles, (n, observed, displayed)
            assert score == (observed & displayed).bit_count() == expected, (n, observed)
    print("Level-one switching profiles, unit-weight optima and traceback agree.")


if __name__ == "__main__":
    default = Path(__file__).resolve().parents[2] / (
        "vaniersel2009-uniqueness.4-optimal-weighted-networks/checks"
    )
    verify(Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else default)
