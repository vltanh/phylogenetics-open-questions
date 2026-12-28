# Minimum-increment additive tree fitting: exact centering and sharp transfer bounds

**Status: Claimed — full original question resolved in prior literature; no new complexity claim.** Recommended catalogue status: solved (published). The pinned Lean build and local axiom audit passed for all nine Solution targets.

Question [farach1995.1](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), Farach–Kannan–Warnow (1995), Section 10, p.178, asks whether minimum-increment additive fitting under L-infinity admits a polynomial algorithm. Ma–Wang–Zhang (1999), Section 3, reports NP-completeness (attributed to Wu–Chao–Tang, COCOON 1998) and gives a quadratic-time factor-three algorithm. The full Wu proof was unavailable; see the manuscript for precise provenance. This package records the published resolution and gives exact threshold and approximation-certificate relationships. No claim of original hardness or improved approximation ratio.

## Results
- One-sided budget b is exactly symmetric radius b/2 centered at D+b/2, for the same witnessing tree; reverse shift is valid for signed lower bounds or D_ij >= e.
- Nonnegative pendant-edge length increments preserve the admissible topology family.
- Any factor-rho symmetric fit of the centered budget instance repairs to a one-sided fit of budget rho b by uniformly increasing pendant lengths.
- The unshifted optima satisfy E <= B <= 2E; a metric quartet attains B/E = 2 exactly.

## Verified formulations of the shared reduction

[#500](variants/farach1995.1-one-sided-hardness-pr-500/) gives the direct threshold-four reduction. [#519](variants/farach1995.1-min-increment-hardness/) strengthens its soundness bound on the same matrix. [#511](variants/farach1995.1-one-sided-linf-hardness/) gives a strict $9/8$ approximation barrier on integer metrics. [#498](variants/farach1995.1-twin-trimming/) gives a generic transfer from two-sided fitting to one-sided fitting with metric inputs.

| Duplicate submission | Retained formal work |
| --- | --- |
| [#499](variants/farach1995.1-one-sided-hardness/) | Centering, triangle and four-point violation bounds, and the approximation transfer |
| [#504](variants/farach1995.1-increment-gap/) | Exact witness and converse for the shared threshold-four matrix, with pendant shift |
| [#512](variants/farach1995.1-one-sided-gap/) | Explicit tree-metric construction and a scaled positive-integer witness |

The numbered PR archive preserves each submission's original files.

## Repository audit
The catalogue row was open with no draft. Searches of all-state PR titles for farach1995.1 and minimum increment returned no hits. The PR path map and matching branch search showed only farach1995.2 (bounded-rate rooting); that is a different question. The check was against the available main snapshot and is not a guarantee against concurrent new branches.

## Layout / reproduction
- docs/paper.tex: complete source manuscript (compile with latexmk -pdf paper.tex in docs).
- lean/IncrementFit/Defs.lean and Main.lean: definitions and nine proved targets.
- lean/palomar/IncrementFit/: standalone Challenge (intentional placeholders), Solution, Comparator configuration and formalization metadata.
- lean/scripts/Audit.lean: axiom inspection commands.
- checks/verify.py: independent exact rational smoke check.

Run:
```sh
python3 checks/verify.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/IncrementFit/comparator.json
```

Lean and Mathlib are pinned to the reference layout v4.37.0-rc1. Comparator may need separate installation, following the reference project's configuration. The Palomar project path is drafts/farach1995.1-minimum-increment-fitting/lean. Challenge placeholders are deliberate; library and Solution have no intentional placeholders. The published NP-completeness theorem, complexity model, tree-metric four-point characterization and general optimization attainment are not mechanized. The Lean statements check the threshold and certificate calculations. The paper explains the tree interpretation. Comparator and NanoDa validation are pending. No compiled PDF is included. AI-generated research draft; no human review.
