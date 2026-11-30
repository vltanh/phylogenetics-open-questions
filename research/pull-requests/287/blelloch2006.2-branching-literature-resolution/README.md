# A sharp envelope for the near-perfect phylogeny branching recurrence

**Status: Claimed — literature resolution with a recurrence refinement.**

Question `blelloch2006.2` is already answered by the original authors' expanded
paper: Sridhar et al. (2007), Section 4.4, Lemma 4.10,
[DOI 10.1109/TCBB.2007.1070](https://doi.org/10.1109/TCBB.2007.1070).
The 2006 paper promised a trade-off for Step 2a that improves its
`O(72^q + 8^q n m²)` bound. The 2007 analysis supplies that trade-off and proves
`O(21^q + 8^q n m²)`, with `20.12^q` in the proof. This is a published resolution,
not a new solution of the original open question.

This package additionally analyzes the precise two-budget recurrence from that
proof. Shifting the cost by one removes its additive branch charge. The resulting
product potential gives base

`324/17 = 19.058823529411...`.

For the explicitly defined maximal recurrence `T`, with `U = T + 1`, the draft proves

`U(b,c) ≤ 2 · 18^b · (18/17)^c`,

`|U(q,q) − (324/17)^q| ≤ 3 · (72/17)^q`, and

`(324/17)^q / 3 ≤ U(q,q) ≤ 2 · (324/17)^q`.

Thus the new base is sharp for this recurrence. The package supplies an exact
rational evaluator and independent closed-form checks. It does not supply a new
phylogeny solver or a lower bound for the BNPP problem.

## Scope and application

The formal model includes the axis bounds `F(0,c) ≤ 1`, `F(b,0) ≤ 18^b` and the
interior inequality

`F(b+1,c+1) ≤ max(18^(b+1), F(b,c+1) + F(b+1,c) + 1)`.

All of these hypotheses are explicit. The interpretation of the coordinates,
the reduction to Steiner instances, algorithm correctness, and the input-size
overhead come from the published algorithm. The conditional runtime consequence
is `O((324/17)^q + 8^q n m²)` under the same normalized recurrence and overhead
accounting. The Lean development proves the recurrence statements; it does not
formalize the published algorithm or its machine-cost model.

The sharpness result concerns the maximal abstract recurrence. It does not show
that every worst-case recurrence tree is realized by phylogenetic input.

## Deliverables

- `docs/paper.tex` and `docs/paper.pdf`: manuscript and rendered paper.
- `lean/BranchingTradeoff/Defs.lean`: canonical pure definitions.
- `lean/BranchingTradeoff/Main.lean`: complete source-reviewed proof drafts.
- `lean/palomar/BranchingTradeoff/`: independent Challenge, Solution, Comparator
  configuration and v0.4 metadata.
- `checks/evaluate.py`: exact rational recurrence table and diagonal certificates.
- `checks/verify.py`: independent binomial formula, recurrence and certificate checks.
- `SOURCES.md`, `SELECTION.md`, `VERIFICATION.md`, `SUBMISSION.md`.
- `submission.zip`, `submission.sha256`, `submission-manifest.json`.

## Verification status

These are **reviewed, uncompiled Lean proof drafts**. Lean compilation, kernel
replay, runtime axiom auditing, Comparator and NanoDa have not been run. The
proved library and Solution have no admitted proofs or added axioms; only the
independent Challenge has intentional statement placeholders. Static checks and
exact rational computations are recorded in `VERIFICATION.md`.

No Palomar submission, acceptance, original-author endorsement, or independent
human review is claimed. The literature audit found no earlier report of the
specific `324/17` recurrence refinement, but this elementary arithmetic
observation has not received an exhaustive novelty review.

## Reproduction

```sh
python3 checks/verify.py
python3 checks/evaluate.py --q 10
python3 checks/package.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
cd ../lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BranchingTradeoff/comparator.json
```

The requested reference layout is `fischer2025-perfect.3-fixing-taxon-extremum`.
Lean and Mathlib are pinned to `v4.37.0-rc1`. Project license: Apache-2.0.
