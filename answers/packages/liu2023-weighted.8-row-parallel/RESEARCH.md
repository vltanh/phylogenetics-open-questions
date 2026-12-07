# Source and weight conventions

Liu and Warnow's [Weighted ASTRID](https://doi.org/10.1186/s13015-023-00230-6)
describes ASTRID's average over loci containing each pair on pp. 4–5,
defines support-weighted paths and branch-length paths on p. 5,
and gives the serial matrix bound in Theorem 2 on pp. 5–6. The
conclusion on p. 18 asks for parallel matrix computation. Experiment 1
uses maximum leaf-to-leaf path length as the normalization scale.
Appendix A on p. 19 gives the `-m n-length` flag.

The corresponding edge weights are one per edge for unweighted
internode distance, preprocessed support for support weighting, and
branch length for length weighting. The paper-linked Rust
[parser](https://github.com/RuneBlaze/internode/blob/3791b7e344869f3beb9f11e3d588e5e4eff788ba/src/tree.rs#L251-L295)
assigns pendant support one and rescales labeled internal supports
by `max(0, (s - lower)/(upper - lower))`. The linked
[command implementation](https://github.com/RuneBlaze/internode/blob/3791b7e344869f3beb9f11e3d588e5e4eff788ba/src/main.rs#L80-L101)
uses bounds 0.333 and 1 for the aBayes preset and bounds 0 and 100 for
the bootstrap preset. When a degree-two artificial root splits an
unrooted edge, its effective weight is the sum of the two lengths or the
maximum of the two supports. The path pass counts that combined edge once.
The adjacency-list algorithm takes these choices as edge preprocessing.

A May 2022 [commit](https://github.com/RuneBlaze/internode/commit/7fe3833240e375f05203fef37953599a65d82742)
introduced gene-wise parallelism. The July 2022
[release](https://github.com/RuneBlaze/internode/releases/tag/v0.0.7-snapshot)
exposes the thread flag. The paper-linked
[March 2023 revision](https://github.com/RuneBlaze/internode/blob/3791b7e344869f3beb9f11e3d588e5e4eff788ba/src/internode.rs#L47-L101)
and revision
[`a467e9a`](https://github.com/RuneBlaze/internode/blob/a467e9ab242075aa47b00c2939e02363cf19d777/src/internode.rs#L47-L101)
allocate dense sum and count matrices per active worker and merge them
serially. The threaded branch uses raw paths for `NLength`. The
[one-thread branch](https://github.com/RuneBlaze/internode/blob/3791b7e344869f3beb9f11e3d588e5e4eff788ba/src/internode.rs#L255-L323)
divides by each positive diameter and applies a common multiplier equal to
the first positive diameter. A co-occurring pair in an all-zero locus
increments the count and contributes zero. The proposed matrix evaluates the
per-locus ratios with common multiplier one.

The manuscript's shared-output schedule avoids dense worker-local matrices
and bounds the effect of a skewed distribution of occurrences. The intact-row
prototype preserves the order of additions within each output cell across
worker counts. The finite checks use metricized synthetic inputs and
separate the exact-real reduction from floating-point behavior.
