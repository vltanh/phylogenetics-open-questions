# Exact theorem correspondence

The finite mathematics uses the same objects on paper and in Lean: finite
categories, explicit categorical probabilities, the full finite iid word space,
and category counts. No probabilistic independence or concentration conclusion
is hidden in an input structure.

| Paper | Lean | Formal scope |
|---|---|---|
| Theorem 1, strict-frequency inequality | `frequency_certificate` | Same finite sets, equal-cardinality competing set, integer scores and strict threshold. |
| Lemma 2, cylinder event | `cylinder_mass` | Product law expanded as a finite sum of products. |
| Lemma 3, false triple collision | `cubic_mass_bound`, `repeated_mass_bound` | Same `Σ p³ ≤ y²` calculation and union over three-element coordinate subsets. |
| Theorem 4, finite-sample inequality | `finite_sample_bound` | Same `3|G|(1−x)^ℓ+C(3ℓ,3)y²`, including all `ℓ ≥ 0`. |
| Corollary 5, exponential form | `finite_sample_bound_exp` | Same replacement by `3|G|exp(−xℓ)`. |
| Theorem 6, explicit sparse inequality | `sparse_sample_bound` | Same conditions `|G|≤n`, `0≤a≤n`, `b≥0`, and `ℓa≥3n log n`, and same exact finite inequality. |

## Background and application boundaries

The tree specialization uses three externally established mathematical facts:

1. A compatible family of `n−3` nontrivial splits determines an unrooted binary
   tree, and every such tree has `n−3` internal splits.
2. Steel (2001), Theorem 1(B) and its proof, supplies the CFN pattern-mass upper
   bound when `p_min ≥ 12 p_max²`.
3. Erdős–Steel–Székely–Warnow (1999), Theorem 4, supplies the inherited
   `Ω(n log n)` maximum-compatibility lower bound (used for unique recovery).

These are cited on paper and are **not asserted as Lean axioms**. This project
does not contain their graph/probability formalizations. The short parameter
substitution for CFN, the asymptotic `O(log³ n/n)` reading of the explicit bound,
and the reference algorithm's runtime analysis are written proofs in the paper,
not additional kernel claims. Thus this is a matching formal draft of the new
finite certificate and probability theorems, not an end-to-end Lean encoding of
the entire CFN graph model or Python implementation.

## Independent challenge

`Challenge.lean` imports only Mathlib. Its definitions are copied verbatim from
`Defs.lean`. Its four requested theorem statements are copied verbatim from the
proof modules. `Solution.lean` imports the proof modules, never Challenge, and
proves the same four statements. `check_alignment.py` verifies these textual
identities and excludes proof placeholders or custom axioms from solution code.

Source review checked the finite model, complement-pattern factor, index set
cardinalities, sign assumptions, and the referenced Mathlib API at the exact
pinned commit. **No compilation or comparator run was performed.** The lack of
kernel verification is a remaining verification step, not a mathematical
assumption.
