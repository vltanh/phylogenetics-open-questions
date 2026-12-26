"""Replay the weighted example against the original SRNJ merge and provider."""

from fractions import Fraction as Q

import numpy as np
from sparsernj.distance_provider import FixedDistanceProvider
from sparsernj.sparse_rnj import _min_D_selector
from sparsernj.utils.algorithms.neighbor_joining import dlca_lm

from orient import Backbone, certify_provider, maximal_guards


def main():
    tree = Backbone(0, [(0, 1, 1), (1, 2, Q(1, 4)), (2, 3, Q(1, 4)),
                        (2, 4, 10), (1, 5, 5)])
    point = (4, Q(4))
    taxa = [3, 4, 5, 6]
    heights = [tree.depth[a] for a in taxa[:-1]] + [Q(5)]
    truth = np.zeros((4, 4))
    for i, a in enumerate(taxa):
        for j in range(i + 1, len(taxa)):
            b = taxa[j]
            height = tree.score(point, a) if b == 6 else tree.depth[tree.lca(a, b)]
            truth[j, i] = truth[i, j] = float(height)
    adm = np.array(heights, dtype=float)[:, None] - truth
    np.fill_diagonal(adm, 0)
    measured = truth.copy()
    for i, j, entry in [(0, 3, 0.5), (1, 3, 3.0), (2, 3, 1.0), (0, 2, 1.75)]:
        assert abs(entry - truth[i, j]) <= 1
        measured[i, j] = measured[j, i] = entry

    native = FixedDistanceProvider(measured, adm, taxa, track_distinct_calls=True)
    a, b = _min_D_selector([3, 4], [5], 6, native)
    assert (a, b) == (3, 5) and native.num_calls == 6
    assert set(dlca_lm(*native.get_dms([a, b, 6]))[0, :2]) == {0, 1}

    certified = FixedDistanceProvider(measured, adm, taxa, track_distinct_calls=True)
    guards = maximal_guards(tree, 1, {3: 1, 4: 1, 5: 1})
    assert certify_provider(tree, 1, guards, certified, 6) == (2, 4, 1)
    assert certified.num_calls == 1
    print("Pinned SRNJ nearest-leaf merge points up; one provider probe certifies the true child")


if __name__ == "__main__":
    main()
