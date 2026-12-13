# WITCH-NG integration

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
caller.

## Standalone test

In an empty directory with this file at `src/lib.rs`, use the following `Cargo.toml` and run `cargo test --release`.

```toml
[package]
name = "matching-tests"
version = "0.1.0"
edition = "2021"

[dependencies]
ahash = "0.7.6"
```

For a direct comparison, use the pinned upstream Cargo.lock and the dependencies `ahash`, `itertools`, `ndarray` and `tracing` from its Cargo.toml. In a separate library crate, expose the upstream `src/matching.rs` as `upstream` and this module as `matching`. In `tests::check`, compare `expected` to `crate::upstream::solve_matching_problem(shape, map.clone())` as well as the sparse output. The overflow test concerns the sparse implementation only.

The [test record](../checks/REVIEW.md) describes the workloads. HMM weight extraction, insertion layout and pipeline measurements on real data remain separate integration tasks.
