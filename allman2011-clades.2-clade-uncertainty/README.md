# Exact conditional calibration of clade invariants

**Question:** `allman2011-clades.2` (Allman, Degnan and Rhodes, 2011).
**Status:** partial research result; source-reviewed **uncompiled Lean drafts**.

The original paper asks how to calibrate clade-invariant values computed from finitely many gene trees. For its Theorem 6 family, this package gives a problem-specific exact conditional test and an integer calculator.

## Established scope

- A gene tree's invariant value is a **signed chain length**. Its absolute value is at most `|A|−1`, despite the invariant's exponential subset notation.
- Swapping the **entire entering lineage blocks** containing the distinguished taxa negates the score. Descendant blocks may have different sizes. If both taxa entered in one block, the score is zero.
- A finite ancestral hierarchy law invariant under this swap has a symmetric score distribution. Mixing over latent partitions preserves symmetry.
- For independent loci, including loci with different symmetric distributions, conditioning on observed magnitudes gives independent fair nonzero signs. The exact conditional variance of the empirical invariant is `sum(z_i²)/m²`.
- The inclusive sign-randomization tail is conservative at every finite sample size. Integer dynamic programming computes its exact numerator without enumerating sign vectors.
- Two explicit symmetric laws on actual rooted binary quartet trees have **identical all-clade marginals but variances `4/3` and `2/3`**. This limitation concerns general finite tree laws; the examples are not claimed to be single-species-tree MSC distributions.

The full paper and proofs are in [docs/paper.tex](docs/paper.tex) and the [rendered PDF](docs/paper.pdf). The paper's numbered results map directly to declarations in `lean/CladeUncertainty/`; the formal coverage table is at the end of the manuscript.

## Practical calculator

Input JSON supplies a fixed candidate `A`, outside set `C`, distinguished `a,b`, and rooted gene trees as nested lists. Every tree must have the same leaf set; internal nodes may have two or more children.

```sh
python3 checks/clade_calibrate.py checks/example.json
python3 checks/verify.py
```

The example returns `p = 1/32` and conditional variance of the empirical invariant `3/8`. The calculator uses exact rational output and arbitrary-precision integer counts.

A small p-value rejects the prespecified invariant null. A large value does not establish a clade. Select `(A,C,a,b)` before inspecting the scores, or use an adjusted prespecified testing family. The theorem assumes independent loci and a block-exchangeable law. Arbitrary gene-tree estimation error is covered only when the observation kernel satisfies the stated equivariance condition. All-zero scores give p-value one, not affirmative clade evidence.

## Verification status

The mathematical arguments and Lean source have been reviewed at source level. **Lean compilation, kernel checking, axiom-audit execution and the Palomar comparator have not been run**, as compilation was not required for this batch. These files are drafts, not machine-verified certificates.

Independent exact checks pass:

| Check | Count |
| --- | ---: |
| Actual tree/invariant checks through five taxa | 20,409 |
| Unequal descendant-block swaps | 123 |
| Sign-DP cases compared to complete enumeration | 1,365 |
| Exact rank-threshold checks | 38,814 |
| Same-marginal quartet laws | 2 |

The finite checks support the arguments but do not prove the unrestricted results. The Python implementation is a prototype tied to the proved recurrence, not extracted verified code or a formally certified runtime implementation.

## Formal and submission layout

```text
docs/paper.tex                         self-contained manuscript
lean/CladeUncertainty/Defs.lean        finite definitions
lean/CladeUncertainty/Invariant.lean   original subset-invariant bridge
lean/CladeUncertainty/Chains.lean      chain geometry and score bound
lean/CladeUncertainty/Swapping.lean    actual descendant-block action
lean/CladeUncertainty/Laws.lean        finite null laws and rank calibration
lean/CladeUncertainty/SignDP.lean      exact recurrence, support and moments
lean/CladeUncertainty/Counterexample.lean  actual quartet-tree obstruction
lean/palomar/CladeUncertainty/        Challenge, Solution, comparator and metadata
lean/scripts/                       source synchronization and future axiom audit
checks/                             exact checks and calculator
```

Lean and Mathlib are pinned to `v4.37.0-rc1`; the dependency manifest pins Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Challenge imports only Mathlib and copies the canonical definitions verbatim. The Solution has identical definitions and theorem signatures and cites the proof library. Only the Challenge contains deliberate theorem holes.

```sh
cd lean
python3 scripts/sync_package.py --check
# The following are future verification commands, not completed checks:
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CladeUncertainty/comparator.json
```

The project path for a submission is `allman2011-clades.2-clade-uncertainty/lean`. The package is prepared for review and subsequent verification; no Palomar submission or acceptance is claimed.

## Source fidelity and remaining work

The [original 2011 paper](https://doi.org/10.1016/j.jtbi.2011.08.006), especially Theorem 6 and its partition-conditioning proof, supplies the biological setting. The formal result states its required exchangeability at the finite hierarchy level. A complete continuous-time MSC construction and conditioning proof are outside the formalization. The generic exact-test principle is classical; see [Hemerik and Goeman (2018)](https://doi.org/10.1007/s11749-017-0571-1).

Remaining tasks: check the Lean drafts; construct the continuous-time model bridge; handle dependent loci and non-equivariant observation errors; treat higher-degree clade invariants; and evaluate inference performance. The broader question remains **partial**. Novelty is a research claim for specialist review.

The-Anh Vu-Le directed the work. OpenAI ChatGPT agents developed the arguments, code and draft manuscript. No independent human review or original-author endorsement is claimed. Apache-2.0, as in the repository license.

## Submission archive

[submission.zip](submission.zip) contains the manuscript source and PDF, the pinned
Lean project, Palomar Challenge/Solution and metadata, executable prototype,
checks, license, and a SHA-256 manifest. [checks/verification.json](checks/verification.json)
records the checks performed and those still pending.

To rebuild and byte-check the archive from this directory:

```sh
python checks/package.py
sha256sum -c submission.sha256
```

The archive is prepared for submission review; compilation and comparator
validation remain pending. No external submission has been made.
