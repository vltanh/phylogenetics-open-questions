# MDC anomalies invisible to every NNI move

**Verification, 29 November 2026.** The pinned Lean build and axiom audit passed. Sandboxed Comparator accepted all 7 targets. The draft notes below record the original review.

**Question:** `than2011.1` (Than–Rosenberg 2011). **Status:** partial advance; original anomaly-zone classification remains open. **Lean:** complete proof scripts supplied, not compiled.

For the five-taxon species tree `S=(((a,b),(c,d)),e)`, choose the three internal branch survival parameters

`exp(−t_ab)=7/10`, `exp(−t_cd)=99/100`, `exp(−t_abcd)=9/10`.

Every rooted nearest-neighbor interchange increases expected MDC cost, by at least

`1668441817/60000000000 ≈ 0.02780736`.

Nevertheless `R=(((a,b),d),(e,c))` has smaller expected cost by

`651578183/60000000000 ≈ 0.01085964`.

Thus checking all NNI neighbors can miss an MDC anomaly. The separate [extension note](EXTENSIONS.md) proves by hand that this obstruction persists for every number of taxa `n≥5`, with explicit finite positive branch lengths, by replacing `e` with a monophyletic block. That note also gives five polynomials characterizing the region where this specific competitor beats an NNI-local optimum.

## Files

- [Draft paper](docs/paper.pdf), [manuscript text](docs/paper.md), [LaTeX source](docs/paper.tex).
- [Finite model definitions](lean/MDCAnomaly/Defs.lean): actual binary trees, pair-merger coalescent recursion, MDC cost, and NNI moves.
- [Proof drafts](lean/MDCAnomaly/Main.lean): exact finite obstruction, rational margins, real mixture-robustness lemma.
- [Palomar package](lean/palomar/MDCAnomaly/): standalone Challenge, Solution, comparator configuration, metadata.
- [Independent checker](checks/verify.py), [exact coalescent implementation](checks/coalescent.py).

## Scope and verification

The Lean definitions generate the five-taxon probability distribution from the finite coalescent recurrence; the result is not a conditional theorem assuming an unverified table of probabilities. The continuous-time interpretation of that recurrence is proved in the paper. The arbitrary-`n` block-substitution, stochastic coupling, and symbolic region are in the separate extension note; only the scalar robustness step is in Lean. Every numbered main-manuscript statement has a corresponding Lean statement, and the manuscript gives the exact claim-to-declaration map.

Exact Python checks passed: all 105 gene-tree probabilities are positive and sum to one; all six NNI margins and the global improvement agree with the reported fractions; all 11,025 five-taxon gene/species cost pairs agree with a separate LCA reconciliation; standard four-taxon probabilities agree with the published formulas. No Lean compilation, comparator run, or axiom audit has occurred. The package is prepared for submission review and is not presented as already accepted or kernel-verified.

```sh
python checks/verify.py
python lean/scripts/sync_challenge_defs.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MDCAnomaly/comparator.json
```

The challenge alone contains intentional theorem placeholders. `Defs.lean`, `Main.lean`, and `Solution.lean` contain no `sorry`, `admit`, or added axioms. Finite proof scripts use `decide`, not native evaluation. Lean and Mathlib are pinned at `v4.37.0-rc1`.

## What remains open

A full characterization of MDC anomaly zones, a general efficient detection algorithm, and the complete Lean formalization of arbitrary-size block persistence. The contribution here is an explicit obstruction to local diagnostics, with an infinite family supplied by the paper. Prior MDC dynamic programming and cost decompositions are credited rather than claimed as new.
