# Finite-feature convergence for TKF91 indirect alignment

Question [`thorne1991.2`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), from [Thorne, Kishino and Felsenstein (1991), pp. 120–121](https://doi.org/10.1007/BF02193625), asks whether alternating parameter fitting and alignment optimization converges.

This package gives a precise finite stopping guarantee for the **original ordered ancestral-link likelihood**, with exact global fitting or a certified fitting-error bound. It also identifies a literal one-column alignment whose fixed-alignment likelihood has no maximum at finite substitution time. The historical numerical Nelder–Mead implementation remains outside the guarantee.

Read the [paper](docs/paper.pdf), [source and novelty notes](docs/sources.md), [research selection](docs/research-selection.md), and [verification report](docs/verification.md).

## Results

For words of lengths `m,n`, let `s = min(m,n)`.

| Result | Guarantee |
| --- | --- |
| Original likelihood factorization | Six counts suffice: four identity counts, mismatched homologous pairs, and deleted-link replacement heads. |
| Feature budget | The six counts sum to at most `s`; pure deletions and ordinary insertion tails are recovered from the lengths. |
| Explicit bound | At most `binomial(s+6,6)` realized features; uniform base frequencies reduce this to `binomial(s+3,3)`. |
| Attained fits | Fixed positive base frequencies and a fixed rational rate ratio admit a continuous rational parameterization on `[0,1]^2`, including saturation limits. |
| Canonical exact alternation | With a fixed injective tie rank and a fixed representative per feature, at most `N−1` changes occur before a stationary comparison, where `N` is the number of realized features. The returned literal alignment is coordinate-optimal. |
| Certified approximate fitting | Accept only improvements larger than a certified global fitting error. Accepted changes strictly improve the true profile; a rejected best-alignment step gives a coordinate-gap certificate. |
| Separate global characterization | Fit every realized feature globally, then choose the largest profile. This jointly optimizes over alignments and the compact parameter domain. |

The finite Viterbi-training principle and generic feature/polytope methods are established prior work, credited in the paper. The contribution here is the explicit TKF91 likelihood bridge, counts and bound, tie treatment, and boundary obstruction. No global-optimum guarantee for every alternating run, continuous optimizer implementation, or new generic polynomial-time theorem is claimed.

The compactification holds the base frequencies and insertion/deletion ratio fixed while fitting deletion and substitution time products independently. Boundary optima can be limiting parameters. A model that fixes the ratio of those two products has a different parameter domain.

## Formal source status

**Agent-reviewed complete Lean draft; not compiled or kernel-verified.** The user requested no compilation. The library contains 66 theorem declarations and no `sorry`, `admit`, or custom axiom. The independent Palomar Challenge has 25 deliberate theorem holes; Solution replays the full proof source with none. The source synchronization audit compares 25 target signatures and 26 named definitions. These are source checks, not a proof that Lean accepts the files.

| Module | Mathematical responsibility |
| --- | --- |
| [Defs.lean](lean/TKFConvergence/Defs.lean) | Concrete words, ancestral blocks, raw likelihood, original and rational indel formulas, realized features, fitting/tie relations. |
| [Model.lean](lean/TKFConvergence/Model.lean) | Consumption identities, six-feature likelihood bridge, uniform-frequency collapse. |
| [Budget.lean](lean/TKFConvergence/Budget.lean) | Stars-and-bars injection and realized-feature cardinal bounds. |
| [Iteration.lean](lean/TKFConvergence/Iteration.lean) | Canonical finite-chain proof, certified improvements and stopping, finite global profiles. |
| [Compact.lean](lean/TKFConvergence/Compact.lean) | Exact exponential reparametrization, continuity, compact attainment, literal mismatch and tie witnesses. |
| [Main.lean](lean/TKFConvergence/Main.lean) | Representatives, literal alignment bridge, concrete stopping bound and coordinate optimum, global optimum. |

The paper's seven numbered result groups are mapped individually to Lean declarations in its final section and the [v0.4 metadata](lean/palomar/TKFConvergence/formalization.yaml). The formal algebra permits some more general real coefficients; the paper states the biological specialization. The continuous-time stochastic derivation of the published transition probabilities is background, not a new formalized birth–death construction.

## Independent computations

[`checks/exact_checks.py`](checks/exact_checks.py) uses only Python's standard library and exact rational arithmetic. It compares direct ancestral-block enumeration with an independently implemented grid feature search; checks raw versus factored likelihoods, boundary cases, count recovery, the mismatch formula and literal ties; and checks exact and certified iterations on an explicitly finite parameter grid.

The recorded run passed on **231 sequence pairs, 7,919 histories, 95,028 likelihood comparisons, 2,235 representative/grid runs, and 1,537 accepted certified steps**. These finite checks do not validate the continuous optimizer or Lean elaboration. The [machine-readable report](checks/results.json) lists all counts and the grid.

```sh
python3 checks/exact_checks.py --output checks/results.json
python3 scripts/sync_palomar.py --check
python3 checks/package_audit.py
bash scripts/build_paper.sh
python3 scripts/build_submission.py
```

The first two commands need Python 3 only. Metadata validation additionally uses PyYAML and jsonschema; the pinned v0.4 schema is included. PDF generation needs a standard LaTeX installation and Poppler. No command above executes Lean.

## Palomar package

The project path is `thorne1991.2-finite-feature-convergence/lean`; the [Palomar directory](lean/palomar/TKFConvergence) contains Challenge, Solution, Comparator configuration, and metadata. Lean and Mathlib are pinned to `v4.37.0-rc1`; the manifest records immutable dependency commits.

The deterministic [submission archive](submission/tkf91-convergence-palomar.zip), its hashes, and the [submission instructions](SUBMISSION.md) are included. Compilation, comparator execution, and the prepared [axiom audit](lean/Audit.lean) are explicitly pending. This package has not been submitted to a registry.

## Credits and license

The user directed the problem selection and requested the package. ChatGPT research agents generated the mathematical draft, source code, checks, and manuscript; separate agents reviewed the model, source arguments, prior work, and paper correspondence. No human line-by-line review or source-author endorsement is claimed. Human authorship has not been assigned. Apache-2.0; see [LICENSE](LICENSE).
