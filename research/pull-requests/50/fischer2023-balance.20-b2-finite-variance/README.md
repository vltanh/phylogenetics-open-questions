# Exact finite-size B₂ variances

**Question:** `fischer2023-balance.20`, Chapter 11 of *Tree Balance Indices: A Comprehensive Survey* ([DOI](https://doi.org/10.1007/978-3-031-39800-1)).

**Result:** explicit formulas for the variance of Shao–Sokal's base-two B₂ index under both the Yule and PDA/uniform models, for every number of leaves. The PDA formula also yields a first-order recurrence using a constant number of rational registers.

**Status:** complete mathematical research draft and **manually audited, uncompiled Lean proof drafts**. Lean, the transitive axiom audit, and Comparator were not run. No kernel verification, external submission, or Palomar acceptance is claimed.

## Formulas

For `n ≥ 1` leaves, write `C_j = binom(2j,j)/(j+1)` and `H²_m = Σ_{j=1}^m 1/j²`.

\[
\operatorname{Var}_{Y}(B_2)=2-2\frac{\binom{2n-2}{n-1}}{4^{n-1}}-H^{(2)}_{n-1}.
\]

Set

\[
D_n=(-1/2)^n+\sum_{j=1}^n(-1/2)^{n-j}C_{j-1}.
\]

Then

\[
\operatorname{Var}_{PDA}(B_2)=
\frac{2(2n-1)(n^2+3n+8)}{(n+1)^2(n+2)}-\frac{4D_n}{C_{n-1}}.
\]

Equivalently, `v₁ = 0` and for `n ≥ 2`,

\[
v_n=\frac{(n-3)(n-2)^2(n-1)}{2n(n+1)^2(n+2)}-
\frac{n}{4(2n-3)}v_{n-1}.
\]

All values through `n` require `O(n)` rational arithmetic operations and a constant number of rational registers. This is not a constant-bit-space claim.

## What is new, and what is already known

[Bienvenu, Cardona, and Scornavacca (2021)](https://doi.org/10.1007/s00285-021-01662-7) proved the means and limiting variances. Their Equation (8) already contains an explicit finite weighted-sum expression for the Yule variance. We credit that expression: the Yule contribution here is the reduced central-binomial formula and its direct leaf-growth proof. The PDA contribution is the nonrecursive Catalan sum and the first-order scalar recurrence.

The leaf-growth proof tracks `Q(T)=Σ_leaf p_leaf²`. Its mean is the normalized central binomial coefficient; the variance increments then telescope. The PDA proof derives first and second raw moment generating series from exhaustive plane-tree root decomposition, and reduces the second moment to a single additional linear denominator. The paper includes both full proofs.

The later-work audit included the [galled-tree B₂ paper](https://doi.org/10.1017/apr.2026.10070) and [Bauman–Rosenberg's 2026 basis-statistics preprint](https://pmc.ncbi.nlm.nih.gov/articles/PMC13735027/), whose covered basis representations exclude B₂. No later occurrence of these two finite formulas was found as of 2026-11-29. This is an audit result, not a guarantee of novelty.

## Model fidelity and formal scope

The Lean definitions contain actual finite binary trees and their B₂ statistic. The Yule expectation is a finite average over repeated uniform leaf splits, retaining multiplicities when different leaves yield the same shape. The tree-level first, collision, and second-moment identities are proved before their averages are taken.

For PDA, the development independently defines the published root-split kernel using a binomial coefficient and the odd double factorial, including `(-1)!! = 1`. It proves that kernel equals the Catalan kernel, and proves equality of the source-kernel finite law and the uniform plane law after random orientation. B₂ invariance under an unordered tree isomorphism is proved. The enumeration is proved complete and duplicate-free. **Uniform plane trees are not confused with uniform unlabelled unordered shapes.**

Lean uses `m = n − 1` internal vertices as its size parameter. The main declarations are `B2Variance.yule_variance` and `B2Variance.pda_variance`; the algorithmic recurrence is `B2Variance.pda_variance_step`. All numbered manuscript results have corresponding proof drafts. The work does not claim the complete finite B₂ distribution, higher moments, or results for additional random network models.

## Contents

| Path | Contents |
|---|---|
| `docs/paper.tex` | Complete paper with source audit and numbered result/proof map |
| `docs/paper.pdf` | Rendered paper, added by the coordinating publication workflow |
| `REVIEW.md` | Mathematical, source, packaging, and PDF review record |
| `lean/B2Variance/Defs.lean` | Theorem-free shared definitions |
| `lean/B2Variance/Yule.lean` | Actual leaf growth, moments, and Yule closed variance |
| `lean/B2Variance/Shapes.lean` | Exhaustive plane enumeration and its exact root kernel |
| `lean/B2Variance/UniformSeries.lean` | Tree-to-generating-series bridge and algebraic reduction |
| `lean/B2Variance/Uniform.lean` | PDA/plane coefficient extraction and finite formulas |
| `lean/B2Variance/PDABridge.lean` | Original PDA kernel, equality of laws, unordered invariance, main PDA statements |
| `lean/palomar/B2Variance/` | Independent Challenge, Solution, Comparator config, v0.4 metadata |
| `checks/verify.py` | Independent exact computations using source kernels and leaf-depth statistics |
| `checks/values.tsv` | Exact means and variances for 1–20 leaves |

The project pins Lean/Mathlib `v4.37.0-rc1` and includes the matching dependency manifest. The Challenge imports only Mathlib and copies the shared definitions; it does not import the library proof. Its 14 intentional theorem holes are the submission obligations. The library and Solution contain no `sorry`, `admit`, additional axioms, or `native_decide`.

## Checks already run

```sh
python checks/verify.py
cd lean
python scripts/sync_challenge_defs.py --check
python scripts/check_statements.py
```

Results:

- Both formulas, both means, the PDA recurrence, and second-moment coefficients matched independent source-kernel calculations through 120 leaves.
- Enumeration, leaf-depth statistics, and every one-step growth identity matched on all 6,918 plane trees with at most ten leaves.
- Direct finite Yule leaf growth matched the source root-split model through nine leaves.
- Fourteen Challenge/Solution signatures and the shared definitions matched exactly; the proof-source hole/axiom scan passed.
- Non-obvious PowerSeries, Catalan, finite-sum, and List API names were checked against the pinned Mathlib source. This is source inspection, not elaboration.

For future validation, the package includes `scripts/Audit.lean` and `comparator.json`. Compile the libraries and Challenge/Solution separately and run Comparator before treating the package as kernel-verified or submitting it as such. No such commands were run for this draft.

## Attribution

AI-assisted research and Lean drafting. Original problem authors were not contacted and do not endorse this draft. The mathematical formulas and manual proof audit require independent external review.
