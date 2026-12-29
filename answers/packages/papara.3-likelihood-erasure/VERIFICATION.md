# Verification record

## Mathematical checks

The proof is a finite reduction of actual keep/discard/gap traces to their counts, with explicit selection traces proving attainability. The cost-difference identities are used with strictly positive coefficients to characterize equality. The likelihood theorem compares an allegedly best trace to the explicit erasing witness at the same parameters. JC closure is proved by recursive leaf, edge-transform and branch-join operations.

The source formalization contains 31 proof declarations and an independent Challenge that states the same targets. The Solution duplicates the concrete definitions and complete proof terms under the Challenge namespace, rather than importing a theorem whose statement was assumed. `lean/scripts/sync.py --check` verifies exact copied definitions, exact headers, full proof replay, Challenge size and absence of `sorry`, `admit`, `axiom`, `unsafe` and `native_decide` in implementation/Solution sources. This is a source check, not a kernel check.

## Paper correspondence

| Paper result | Formal proof |
| --- | --- |
| Lemma 1 | `count_query`, `select_query`, `select_counts`, `select_valid`, `capacities`, `valid_bounds`, `erase_excess`, `full_excess` |
| Theorem 2 | `erased_optimal`, `full_optimal`, `tied_primary_iff`, `expensive_mismatch_iff`, `cheap_mismatch_iff`, `every_tied_retention`, `gapCharge_eq_zero_iff` |
| Theorem 3 | `zero_kept_bad_iff_likelihood_best`, `global_erasure` |
| Theorem 4 | `jcStep_valid`, `join_valid`, `message_valid`, `jc_probability_bounds`, `jc_likelihood_bound`, `jc_zero_edge_parameter` |
| Proposition 5 | `full_likelihood_tied_formula`, `null_factorization`, `full_likelihood_neutral` |

The remaining targets are the explicit witness feasibility and count lemmas. Runtime semantics, actual executable behavior, and a separately formalized finite-tree-to-pruning-expression translation are outside the formal target scope. The paper defines the finite pruning expressions directly.

## Executed exact checks

`python3 checks/verify.py` passes:

- 13,797 instances of the literal published affine recurrence against the exact full optimal-count spectrum; every AC query through length 8, widths 0–8, mismatch penalties 1/3/5 and insertion penalty 3.
- 465 independent exhaustive normalized-trace comparisons, inspecting 10,211 literal traces through query length 4 and reference width 4.
- 4,285 exact-rational JC transforms and 3,225 coordinatewise joins, including zero/one edge boundaries, message positivity, the 1/4 bound and power inequalities.
- 2,667 likelihood instances, with null-C emissions below/equal/above the corresponding phylogenetic probability.
- The coordinating agent independently implemented a different DP and checked 1,134 mixed-query instances with reference-gap opening 4 and extension 1. This supports the proof's reliance on positive gap costs, rather than the particular opening default.

The manuscript was built twice with the same SHA-256 digest. Every page was rendered with Poppler and visually checked. The v0.4 metadata schema, deterministic source archive, and extracted-file checksums passed.

## Lean build and Comparator

Lean `v4.37.0-rc1` with Mathlib pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` built the library and both Palomar modules. The original 31 target statements are preserved, with Lean identifier quoting added for `λ` and `hλ`. The kernel inspected the axioms of the 31 original library proofs and the 31 independent Solution proofs. All use only `propext`, `Classical.choice`, and `Quot.sound`. Comparator accepted all 31 Solution targets using the Lean default kernel. The local run disabled NanoDa in a temporary configuration because its executable was unavailable.
