# Draft Lean source

The Lean draft uses the paper's finite weighted route sums, inclusive anchor intervals, separated feasible masks and conditional posterior. Strict topological ranks represent the DAG, with zero weights for absent arcs. The rectangle area bound explicitly records the geometric part of the preprocessing argument. The forward and backward algorithms, arithmetic operation bounds, deque implementation and repeat-placement example are presented in the manuscript. Lean compilation is deferred.

The six incomplete proof declarations are:

- Theorem 1, `ProfileBlocks.interval_factorization` and `ProfileBlocks.rectangle_bound`.
- Theorem 2, `ProfileBlocks.block_posterior_nested`, `ProfileBlocks.first_start_window`, `ProfileBlocks.optimal_mask_recurrence` and `ProfileBlocks.mask_coverage`.

The toolchain and Mathlib revision are pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. The copy in the standalone archive contains Palomar Challenge and Solution modules with the same unfinished proof targets and matching comparator configuration. The Palomar status is unchecked.
