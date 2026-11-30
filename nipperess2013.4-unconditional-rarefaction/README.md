# Unconditional PD rarefaction covariance

**Question:** `nipperess2013.4` (2013). **Status: Partial.**

For a fixed reference tree and iid original observations, this draft gives an exact, count-based unbiased estimator of covariance between mean PD rarefaction curves at depths `m` and `k` when `m+k <= n`. Variance is the case `m=k`. No unbiased statistic works universally beyond that threshold: a rooted two-tip tree with strictly positive edge lengths 1 and 2 already gives a sharp obstruction.

The generic U-statistic construction is classical and credited. The claimed application is the explicit branch-count computation and sharp PD-specific estimability boundary. The literature already partially answers this question: Chao et al. (2015) provide bootstrap unconditional variance. We do not claim a new general U-statistic variance estimator.

## Exact target

The statistic is the **mean over all rarefied subsets of one observed sample**. Its covariance is then taken across **fresh iid original samples**. This differs from conditional sampling variance within one fixed sample.

For observed cut sizes `a=|A_e|`, `b=|A_f|`, `c=|A_f minus A_e|`, the disjoint avoidance probability has `m+1` binomial summands. All ordered edge pairs require `O(E²(m+1))` such terms after cut counts are available. The executable can swap depths to shorten the sum. Binomial evaluation, arbitrary-precision bit costs, and cut preprocessing are separate.

The results hold for every finite sample size, finite cut family and real edge weights. Rooted phylogenetic trees are a special case; neither a clock nor binary topology is assumed. The necessity witness has positive edge lengths, so no zero-edge or root-tip convention is required.

## Files and proof scope

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex): six numbered mathematical results, full proofs, references, and declaration map.
- [Lean project](lean/): actual finite product-law expectation, actual selected subsets, count computation, unbiasedness, and polynomial obstruction.
- [Palomar package](lean/palomar/UnconditionalPD/): independent Challenge, matching Solution, Comparator configuration and official v0.4 metadata.
- [Exact executable](checks/estimator.py) and [independent checks](checks/verify.py).
- [Source audit](docs/SOURCES.md), [selection audit](docs/RESEARCH.md), [full batch selection](SELECTION.md), and [source-review record](docs/VERIFICATION.md).
- [Submission archive](submission/palomar-submission.tar.gz), with [SHA-256 manifest](submission/SHA256SUMS) and [submission instructions](docs/SUBMISSION.md).

**Lean status: source-reviewed, uncompiled draft.** There are no intentional admissions or custom axioms in the library or Solution. The independent Challenge intentionally has 17 proof placeholders. No Lean elaboration, kernel verification, executed axiom audit, Comparator/NanoDa run, or Palomar submission is claimed. The supplied audit enforces the standard-axiom whitelist when run later.

The formal statements use the actual sample law, rather than hypotheses asserting the desired expectations. The numbered paper results match the targets listed in `lean/scripts/sync_challenge.py`. Arithmetic term counts describe the stated mathematics, not extracted program runtime. The two optional executable optimizations (swapping depths and the nested-cut shortcut) are checked independently; they are not separate Palomar targets.

## Reproduce

```sh
python3 checks/verify.py
python3 checks/estimator.py
python3 lean/scripts/sync_challenge.py --check
python3 checks/source_check.py
python3 checks/package.py
```

The exact checks passed 4,326 pair-table comparisons with actual disjoint subsets, 1,596 nested shortcuts, 4,776 actual subset means, 193 full iid covariance identities, and 35 high-degree obstructions. These tests enumerate fresh original sample words, as well as rarefied subsets. They do not only compare two rearrangements of the proposed formula.

After installing the pinned Lean/Mathlib dependencies, the remaining validation commands are:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/UnconditionalPD/comparator.json
```

To rebuild the PDF, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `docs/`, then render and inspect it. The proof project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, following the Fischer reference layout.

## Remaining scope

This is an exact fixed-tree iid result, not a complete resolution of every interpretation of unconditional phylogenetic uncertainty. Dependent observations, estimated trees and alignments, unseen branches, data-dependent reference selection, soft placement uncertainty, coverage-selected depths, extrapolation, confidence-interval calibration, and optimal fast aggregation across all edge pairs remain open here. The impossibility result concerns **exact universal unbiasedness**; it does not forbid useful biased estimators or bootstrap methods.

The unbiased variance estimate can be negative: with two observations at each tip of the positive two-tip tree, `n=4` and `m=k=2`, it equals `-5/12`. A covariance matrix assembled from these estimates need not be positive semidefinite. The estimator therefore does not automatically supply real standard errors or calibrated confidence intervals. The executable preserves the signed exact rational output; clipping generally loses unbiasedness.

## Credits and license

Prepared by AI agents at the repository maintainer's request. Authorship and publication decisions remain for maintainer review. No human peer review is claimed. A generic subset-splitting lemma and audit/dependency scaffolding are reused with attribution in [UPSTREAM.md](lean/UnconditionalPD/UPSTREAM.md). New mathematics, interpretation, source/API review and computation are described in the metadata.

Apache-2.0, following the repository license.
