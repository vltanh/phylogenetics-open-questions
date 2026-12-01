# Integration review — 30 November 2026

**Result status: Claimed.** This is an unpublished project answer to `eriksson2004.5`, not a literature solution. The formal targets, proof library and exact computational checks pass with the scope below.

Original PR [#204](https://github.com/vltanh/phylogenetics-open-questions/pull/204) head: `7c3c6db328b15ff5616963027f315d84f9c770fe`.

## Source and model fidelity

The [original author PDF](https://www.nickeriksson.com/pdf/phylogenetic-paper.pdf), Section 1, explicitly relaxes the row-sum-one constraints and defines the polytope as the convex hull of the four transition-count vectors for all labelings of every observed vertex. Its Section 3, Conjecture 4, proposes a uniform vertex bound for binary trees. The formal model uses exactly those count vectors, an actual rooted full binary tree type, literal edge-labeling recursion and Mathlib's real convex hull. Root distribution contributes no varying count coordinate.

For every integer `k ≥ 1`, the construction has `30k² + 42k − 1` tree vertices and at least `k + 1` distinct exposed polytope vertices. The proof route follows the manuscript: literal root-conditioned maximum and attainment, skeleton completion, insulated hinges, comb assembly with the actual root correction, affine support regimes, unique exponent profiles, a finite penalty for `1 → 1` transitions, and strict linear exposure in the full convex hull. Multiple labelings can share a maximizing exponent vector; the proof distinguishes those notions.

The square-root growth interpretation concerns the largest vertex count among trees of size **at most** `n`; it is a paper consequence of the exact size formula, not a separate Lean asymptotics theorem. Row-normalized stochastic attainability, every exact tree size, optimal growth, quadratic generation and Gröbner bases are separate questions. No extra mathematical hypothesis is added to the construction or unboundedness result.

## Statement preservation and repairs

All **53 original library theorem headers** and all twelve original Challenge/Solution targets are unchanged. The complete shared definition block remains byte-identical to the original PR and is copied verbatim into the independent Challenge. A `noncomputable section` outside that block allows classical real operations; the `scoreMap` definition is marked noncomputable with its original type and expression.

The proof repairs keep the original mathematical argument. The literal-labeling upper-bound proof rewrites the score sum before normalization and preserves its induction inequalities. Gadget and comb proofs explicitly expose the leaf recurrence, normalize successor casts and affine coefficients, and use the already proved nonnegative hinge bound. The touching-line proof first derives equality of slopes and then cancels the common term. The convexity proof uses the surviving variable after an equality substitution. No target was weakened, no construction changed, and no project axiom, admission, `native_decide` or assumed optimization statement was introduced.

## Executed checks

- Pinned Lean/Mathlib `v4.37.0-rc1` build passes; successful final build/target-audit evidence is in **batch 3533**. All **12** target dependencies are permitted.
- Independent copied-definition Challenge comparison passes all **12** targets with both the **NanoDa** and **Lean default** kernels (`final-comparator.log`). Solution imports the substantive library and never imports Challenge.
- The shipped executable whole-library/Solution audit checks **333 declarations** and rejects dependencies other than `propext`, `Classical.choice` and `Quot.sound`.
- Static synchronization and package checks confirm identical shared definitions and complete target headers, no source admissions outside Challenge, the dependency pins, and the offline v0.4 metadata schema. The checker distinguishes its static work from the separately executed kernels.
- Independent exact arithmetic over the actual constructed trees and **all** vertex labelings passes **192 parameter checks** and **90 unique-profile checks**, `1 ≤ k ≤ 12`, reaching **4,823 tree vertices**. It allows `1 → 1` edges and uses the finite penalty `−n`; it does not assume the favorable face or copy the support recurrence. Coordinatewise minima and maxima over all tied optima certify the claimed unique count vectors. These finite checks supplement the universal proof.
- The six-page paper PDF is rebuilt and all pages visually inspected; no overfull boxes or undefined references remain. The deterministic submission archive, manifest, payload bytes and archive hash are verified by `checks/check_package.py --archive`.

Machine evidence is retained under `~/.local/state/agent-scratch/phylogenetic-pr-integration/binary-viterbi/`: `batch-3533`, `final-comparator.log`, `full-audit.log`, `target-fidelity.json`, `exact-checks.log`, `source-audit.log`, and the PDF/archive records. Build products and private scratch are excluded from the submission payload.

## Literature, duplicates and credits

[Kuo's path boundedness result](https://arxiv.org/abs/math/0401342) concerns the path case; it does not prove the uniform binary-tree conjecture. Targeted searches for the source conjecture and binary-tree Viterbi vertex bounds did not identify a complete published resolution. This is a limited search finding rather than an exhaustive priority claim. The catalogue has one canonical package for this question. The repository's path-cubic and broom-generator packages address different algebraic questions.

The original team developed the construction, manuscript, Lean proofs and independent computational check, with separate AI mathematical review. Integration compared the original source, manuscript and formal model, repaired elaboration while preserving statements, and ran the pinned build, axiom audits, both kernels, exact checks and artifact refresh. Work was performed through OpenAI Codex. No source author was contacted; independent human review and Palomar registry submission remain pending.
