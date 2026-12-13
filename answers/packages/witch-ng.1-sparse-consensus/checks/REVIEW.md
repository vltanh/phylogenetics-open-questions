# Kernel checks

The direct Rust comparison uses the unmodified [upstream matcher](https://github.com/RuneBlaze/WITCH-NG/blob/301643d86d5eca66d294ac8a2dc2dd119fa3ef42/src/matching.rs) with Git blob `52b893343040660775c1b6166ab98dd59274d928`. The release build uses rustc 1.85.1, ahash 0.7.6, itertools 0.10.3, ndarray 0.15.4 and tracing 0.1.35. The standalone module passes the same local tests with ahash 0.8.17.

`compressed_ties` exercises subsets of a spaced grid with missing, negative, zero and positive entries. `rounded_ties` uses a fixed seed and includes subnormal values, decimal inputs and the binary64 precision boundary at 2^53. The embedded dense recurrence, the upstream module and the sparse implementation agree on the full mapping in each case. The sparse overflow check rejects a nonfinite accumulated score.

## Synthetic timing experiment

On an AMD Ryzen 9 9955HX3D, use a square alignment of side `n`. For each zero-based row `i` give weight 1 to columns `i + d < n` with `d` in `{0,1,4,16,64}`. There are no other keys. Both implementations return the identity mapping. Timings in microseconds are medians of five release-mode calls after one warmup, alternating order. Each timed call takes an owned map cloned before starting the clock. The elapsed time includes coordinate processing, score calculation and traceback.

| Side | Upstream | Sparse |
|---|---|---|
| 256 | 351 | 59 |
| 512 | 1358 | 126 |
| 1024 | 4992 | 302 |
| 2048 | 25732 | 641 |
| 4096 | 120639 | 1270 |

The diagonal band keeps the support linear in `n`. A dense matrix has a different cost balance. This experiment excludes HMM fitting, scoring and downstream alignment formatting.
