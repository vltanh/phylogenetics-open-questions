# Near-optimal SP alignments can lose all reference homology

**Question:** `durand1996.2`, Durand–Farach-Colton's smoothness question (1996 technical report; 2002 chapter). **Status: partial progress; source-reviewed, uncompiled Lean draft.**

For every number of rows `k ≥ 2` and integer precision `r ≥ 1`, this package constructs distinct words over the fixed binary DNA alphabet `{C,G}` with a **unique** unit-cost sum-of-pairs optimum, and another alignment with:

- cost ratio exactly `1 + 1/r`;
- lost reference homology exactly `100%`.

For `r=100`, the candidate costs only 1% more while losing every one of the unique optimum's labelled residue pairs. The example is uniform in `k`, uses distinct words with at most two constant runs, ordinary unit substitution/gap costs, and has no tie at the optimum. The statement concerns homology relative to the score optimum; it does not identify that optimum with evolutionary ground truth.

## Construction and proof

Let `q ≥ 1`, `K = k−1`, `L = qK`, and `n ≥ K`. The input in row `i` is

```text
C^(n+q i) G^(q (K−i)).
```

Write `D = sum(i<j) (j−i)` and let `P` be the number of row pairs. The unique optimum is ungapped and costs `qD`. The other alignment has row

```text
gap^(K−i) C^(n+q i) G^(q (K−i)) gap^i.
```

It costs `(q+1)D`. It retains no reference pair and loses all `(n+L)P` pairs. Setting `q=r` and `n=K` gives the exact cost ratio above with maximal homology loss.

The proof covers **every competing finite matrix**. For a pair of equal-length rows, let `d` be the difference in C counts and `t` the number of one-sided gaps in either orientation. Their projection costs at least `d+t`. Attaining the sum of the `d` bounds forces all pairwise gap counts to vanish. Every column is then ungapped, and residue order fixes the entire optimal alignment.

## Deliverables

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean definitions](lean/HomologyInstability/Defs.lean), [arbitrary-matrix count and uniqueness proof](lean/HomologyInstability/Counting.lean), [explicit construction](lean/HomologyInstability/Construction.lean), and [uniform precision theorem](lean/HomologyInstability/Main.lean).
- [Independent Palomar Challenge](lean/palomar/HomologyInstability/Challenge.lean), [Solution](lean/palomar/HomologyInstability/Solution.lean), [comparator](lean/palomar/HomologyInstability/comparator.json), and [v0.4 metadata](lean/palomar/HomologyInstability/formalization.yaml).
- [Submission archive](submission.zip), [source/literature record](docs/RESEARCH.md), and [verification record](docs/VERIFICATION.md).

## Paper–Lean correspondence

| Paper | Lean declaration |
| --- | --- |
| Lemma 1, including the strict charge for gaps | `count_difference_bound` |
| C-count specialization | `alignment_pair_lower_bound` |
| Distinct input words | `distinct_input_rows` |
| Theorem 2: lower bound and attained optimum | `sp_lower_bound`, `diagonal_cost` |
| Theorem 2: unique matrix and reference homology | `optimum_no_gaps`, `optimum_diagonal`, `optimum_homology` |
| Valid shifted matrix, ordered placements, no empty columns | `shiftedAlignment` and its constructor proofs |
| Theorem 3: cost | `shifted_pair_cost`, `shifted_cost` |
| Theorem 3: exact labelled homology | `shifted_retained_iff`, `shifted_retained`, `shifted_lost` |
| Positive ratio denominators | `optimum_positive`, `reference_positive` |
| Corollary 4: arbitrary integer precision | `arbitrary_precision_obstruction` |

The Lean challenge uses exact cross-multiplied integer identities for the ratios. Its definitions use an actual finite matrix plus strictly increasing placements of labelled residues. Optimality and uniqueness are derived, not postulated as structure fields. `P` is represented by the cardinality of the finite type of ordered row-index pairs with `i<j`; `D` is the same finite sum as in the paper.

## Verification and reproduction

Completed: mathematical and source review, exact independent DP on six small instances (including the number of optimal alignment paths), matrix score/homology checks, and exact shared-definition/theorem-signature synchronization. The library and Solution contain no `sorry`, `admit`, or problem-specific axioms. The Challenge's 16 intentional holes are the independent submission specification.

**Lean compilation, kernel checking, Comparator, and NanoDa were not run.** A complete draft proof is supplied; kernel acceptance is not claimed. No external Palomar submission has been made.

```sh
python3 checks/independent_dp.py
python3 lean/scripts/package_targets.py --check
python3 checks/package_check.py
```

Subsequent verification, in `lean/`, is configured for pinned Lean/Mathlib `v4.37.0-rc1`:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/HomologyInstability/comparator.json
```

Rebuild the manuscript with `latexmk -pdf paper.tex` in `docs/`. Rebuild the archive with `python3 checks/make_submission.py`.

## Scope remaining open

This rules out a uniform worst-case smoothness guarantee for unit-cost SP, even with distinct inputs and a unique optimum. It does not classify all alignment objectives, prove failure of a specific approximation algorithm, or establish inconsistency under a fixed evolutionary model. Positive guarantees under restrictions on repeated sequence, other cost families, and biologically justified smooth objectives remain open here. The broad phenomenon is known; the claimed contribution is this explicit combination of strengthened assumptions and exact formulas.

The-Anh Vu-Le directed the work. ChatGPT agents wrote and reviewed the draft. No human review is asserted. Apache-2.0; see [LICENSE](LICENSE).
