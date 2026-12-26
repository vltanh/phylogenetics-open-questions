# Ranked-tree F-matrix cell update

The [Lean theorem](lean/RankedBalance/Main.lean) proves the signed interval update for two ranked shapes with the same number of leaves. At a split, the removed branch changes the number of surviving lineages in each earlier column whose rank is at least its birth rank. The new branches have the current rank, so they do not contribute to the earlier columns. Subtracting the two updates gives the signed interval used in the squared Euclidean distance algorithm.

The finite enumeration records every legal branch split and relates its active list to the list rebuilt from the birth ranks. This makes the removed branch's membership in the active set explicit, including when two branches have the same birth rank.

Run `lake build` and `lake env lean scripts/Audit.lean` from the [Lean project](lean/). The [comparison configuration](lean/palomar/RankedBalance/comparator.json) targets the matrix cell identity. The distance algorithm's running time and the Yule fluctuation law belong to the manuscript.
