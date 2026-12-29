"""Compare the interval algorithm against independent greedy reruns."""
import numpy as np
from selective import allows, angle_mass, calculate, intervals


def verify():
    examples = 0
    for seed in range(20):
        rng = np.random.default_rng(seed)
        rows = rng.normal(size=(7, 8))
        for step in (3, 4, 5, 6):
            report = calculate(rows, step)
            meridian = report["meridian"]
            rules = list(meridian.rules())
            for z in np.geomspace(.01, 100, 61):
                assert allows(rules, z) == meridian.rerun(z)
                assert allows(rules, z) == any(lo < z < hi for lo, hi in report["intervals"])
            assert 0 < report["selection_mass"] <= 1 + 1e-12
            assert 0 <= report["conditional_tail"] <= 1 + 1e-12
            examples += 1
    # Two disjoint retained components; a strict all-zero tie excludes all coordinates.
    assert list(intervals([((1., -3., 2.), False)])) == [(0., 1.), (2., np.inf)]
    assert list(intervals([((0., 0., 0.), True)])) == []
    # Dimension three gives a uniform U.
    assert abs(angle_mass(1., 2., 1.) - .3) < 1e-14
    print(f"{examples} adaptive prefixes, 61 reruns per prefix, and boundary cases passed.")


if __name__ == "__main__":
    verify()
