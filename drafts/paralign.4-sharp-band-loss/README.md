# Exact score loss of the best diagonal band in local alignment

**Question:** [`paralign.4`](../../questions.tsv), Rognes (2001),
[DOI 10.1093/nar/29.7.1647](https://doi.org/10.1093/nar/29.7.1647).
The author proposes speeding up the final Smith-Waterman stage with a diagonal
band while losing little sensitivity.

**Result:** an exact worst-case score obstruction, including an optimally chosen
band center. For every `R >= 2`, `k >= 1`, and span `w >= 0`, take

```text
X = A^(R*k), Y = (A^R C)^k
match = +1, mismatch = -R
gap of length L costs (R-1) + (L-1)
```

The full local optimum is `R+k-1`. The best alignment over **every translated
band of w+1 consecutive diagonals** has score `R + min(w,k-1)`. Two explicit
affine-state potentials give the upper bounds; the operation word
`M^R (I M^R)^min(w,k-1)` attains them. The proofs allow arbitrary local starts,
terminal gaps, and adjacent opposite gap runs; the attaining paths use no
opposite adjacent gap runs.

For the single fixed scheme `R=3`, these are the two-letter DNA strings
`A^(3k)` and `(AAAC)^k`, with opening cost 2 and extension cost 1. For `k >= 3`,
a span-2 band has best score 5, whereas the full score is `k+2`.

## Exact strengthening

- Every feasible integer target `T` has minimum span `max(0,T-R)`.
- The full optimum is recovered exactly when `w >= k-1`.
- For a rational fraction `0 <= alpha <= 1`, score retention is equivalent to
  `alpha*(R+k-1) <= R+w`.
- For every positive integer `N`, the choice `k = N*(w+R)+1` gives
  `N * best_band_score < full_score`.
- More generally, every alignment has score at most its **endpoint diagonal
  displacement plus R**, without an assumption that it stays in a band.

This is partial progress on the original question: it rules out a uniform
retained-score guarantee from narrow diagonal banding alone. It does not measure
biological detection sensitivity, establish computational hardness, or rule out
average-case guarantees, moving corridors, or restricted input classes. Classical
banding and potential arguments are credited; novelty is claimed only as a draft
for the exact family and its consequences, pending independent literature review.

## Files

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex): five pages, complete proofs.
- [Main Lean statements](lean/BandLoss/Main.lean), with literal path definitions,
  both potentials and constructive witnesses in the same project.
- [Independent Challenge](lean/palomar/BandLoss/Challenge.lean),
  [Solution](lean/palomar/BandLoss/Solution.lean),
  [Comparator configuration](lean/palomar/BandLoss/comparator.json), and
  [v0.4 metadata](lean/palomar/BandLoss/formalization.yaml): 18 targets.
- [Research/source audit](RESEARCH.md), [verification record](VERIFICATION.md),
  [submission instructions](SUBMISSION.md), and [submission.zip](submission.zip).

The independent Solution repeats the proof sources under the Challenge namespace.
This preserves the genuinely inductive `Node`/`Walk` definitions rather than
assuming a bridge between separate copies of those types.

## Reproduction

```sh
python checks/verify.py
python checks/solver.py --block-length 3 --blocks 10 --span 2 --target 8 --verify-dp
python lean/scripts/sync_challenge.py --check
python checks/package.py --check
```

The Python checks cover 48 full optima; 480 band instances, each over all
translations; 4,824 target decisions; 480 witnesses; 325,130 explicitly enumerated
paths; 21,600 potential edges; and 2,280 reciprocal-factor instances.

Optional subsequent formal validation, **not performed for this draft**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BandLoss/comparator.json
```

## Formal status

**Source-reviewed, uncompiled Lean draft.** Compilation, kernel checking, actual
axiom inspection, Comparator and NanoDa execution remain pending. Static checks
find no proof admissions or custom axiom declarations outside the intentional
Challenge holes. No external Palomar submission, acceptance, or human peer review
is claimed. The Python solver is independently tested but is not formally refined
to Lean. The package follows `fischer2025-perfect.3-fixing-taxon-extremum` without
inheriting its verified-status claims.

The-Anh Vu-Le directed this work. OpenAI Codex drafted the mathematics, code and
paper and performed automated/source reviews. Apache-2.0, as in the repository.
