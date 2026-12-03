# WITCH-NG integration draft

`matching.rs` is a proposed replacement for `src/matching.rs` in
[RuneBlaze/WITCH-NG at 301643d86d5eca66d294ac8a2dc2dd119fa3ef42](https://github.com/RuneBlaze/WITCH-NG/tree/301643d86d5eca66d294ac8a2dc2dd119fa3ef42).
It preserves the public `solve_matching_problem` signature and its query-to-backbone
mapping. The caller continues to construct the same aggregated weights. No HMM
search, profile training, probability normalization, or multi-query insertion
layout is changed by this proposed module replacement.

The source uses only the existing `ahash` dependency and the Rust standard library.
It checks finite input weights, coordinate validity, the signed output coordinate
range, and finite accumulated scores. The mathematical guarantee in the paper
uses exact arithmetic. The binary64 implementation follows the same local
addition/max recurrence; input weight aggregation is performed by the existing
caller. Floating-point, compiler, and complete-pipeline verification remain
separate validation tasks.

## Verification status

The Rust file has been reviewed as source but has **not been compiled or run**:
this environment has no Rust compiler. The accompanying Python implementation
has an exact-rational interface and an experimental binary64 mode. Independent
dense and brute-force checks validate its mathematical score and traceback.
Those checks do not establish Rust compilation or end-to-end WITCH-NG speed.

## Applying the change for validation

In an isolated checkout of the pinned upstream revision, save its original
`src/matching.rs`, copy this file to that location, and use the upstream build
and test commands. Compare the output mappings with the saved dense version on
the supplied fixtures and representative real query/HMM weight maps before
running full biological benchmarks. The research PR contains this integration
draft; it does not modify the upstream WITCH-NG repository.
