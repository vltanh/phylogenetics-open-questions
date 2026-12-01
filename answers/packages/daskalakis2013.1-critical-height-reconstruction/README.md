# Polynomial-length reconstruction with critical indels

**Question:** `daskalakis2013.1` (Daskalakis–Roch, 2013, Section 6).

The draft proves polynomial sequence-length reconstruction of the **unrooted topology** for arbitrary-height bounded-edge trees when insertion and deletion rates agree on every edge. Rates may vary between edges. The model is an unconditioned continuous-time process and may include an immortal insertion source. No molecular clock, branch discretization, or Kesten–Stigum upper bound is imposed.

The result covers fair binary substitutions and any fixed finite-state stationary substitution model with a known common eigenfunction, including a fixed known GTR model.

## Quantitative result

For `n` leaves, accumulated root-path indel intensity at most `D ≥ 1`, absolute correlation tolerance `ε`, and failure probability `δ`, choose

```
B = ceil(16 C n² / (δ ε²))
L = ceil(2²¹ n² B² D / (δ ε²))
K = 8 B L
```

Here `C = max(3, Eπ[w⁴])`; `C = 3` in the binary case. The estimator reads only the first `2BL` sites of each leaf. With probability at least `1−δ`, every required prefix exists and all pairwise exponential distances are approximated within `ε`. The root-prefix requirement is

**`K = O_C(n⁸ D δ⁻⁴ ε⁻⁸)`.**

Combining this with the published reconstruction theorem for distorted distances gives polynomial root length on arbitrary-height trees with edge weights in a fixed interval `[f,g]`. The constants are conservative. This is a theoretical polynomial guarantee, not a practical sequence-length recommendation.

## What is new and what is credited

Daskalakis–Roch supply the block-contrast method and its conditional fourth-moment analysis. The new argument uses critical prefix second moments to control the relevant boundaries on arbitrary-height trees, including a leaf-prefix availability bound. It estimates all correlations in **absolute** error; distant pairs need not have accurate logarithmic distances. Daskalakis–Mossel–Roch's existing distorted-metric reconstruction then assembles the tree.

Andoni–Braverman–Hassidim already give general-tree guarantees in a different, length-conditioned model with vanishing indel probabilities. Ganesh–Zhang give much shorter sequences under depth and rate restrictions. Both are credited. No claim of first arbitrary-tree indel reconstruction in all models is made.

## Paper and formal scope

- [Manuscript PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact paper-to-Lean coverage](COVERAGE.md).
- [Research and source audit](RESEARCH.md).
- [Verification record](VERIFICATION.md).

The paper contains a complete draft mathematical argument. The Lean component is a **source-reviewed, uncompiled certificate formalization**. It now constructs actual finite stationary Markov kernels and independent site/block laws, derives all block moments and zero cross moments, and proves the full four-term risk bound for history laws with potentially infinite support. Conditional state spaces may depend on the history. The estimator uses only observed tip letters; ancestral marks are integrated out.

The strongest target derives conditional bias and variance rather than assuming them. Its remaining model interface is explicit: the actual global state law must have the displayed observed pairwise product-law projections, and the prefix/survival counts must satisfy the stated moments and deterministic homology sandwiches. Constructing that interface from the sequence-valued CTMC remains unfinished in Lean, as does the cited tree-assembly theorem. This is a stronger research checkpoint, not end-to-end formal verification of the CTMC reconstruction corollary.

The independent Challenge and Solution have **43 matching targets**. Production and Solution files contain no proof holes or custom axioms. The Challenge contains the 43 intentional obligations. Lean compilation, executable axiom auditing, Comparator, NanoDa, and external Palomar submission have not been performed.

## Reproduce

Run the exact checks and source synchronization without Lean compilation:

```sh
python checks/verify.py
python checks/states.py
python checks/source_check.py
python lean/scripts/build_submission.py --check
```

Rebuild the paper:

```sh
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The optional future machine-verification commands are:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Lean is pinned to `v4.37.0-rc1`; the manifest pins Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. These commands are supplied for a later verification pass, not reported as executed. Comparator setup and execution remain a separate future verification step.

## Reference calculator

`checks/estimate.py` computes exact rational fixed-block correlations from a JSON map of taxon names to sequences. It accepts an optional rational contrast map. For binary strings:

```sh
python checks/estimate.py sequences.json --blocks 3 --length 20
```

The calculator implements the statistic only. It does not implement the cited Daskalakis–Mossel–Roch tree-assembly procedure, choose practical block sizes, or provide an extracted verified program. The running-time statement in the manuscript counts arithmetic operations; bit complexity requires a representation for the contrast.

## Submission layout

The project path is `daskalakis2013.1-critical-height-reconstruction/lean`. The independent problem, solution, comparator and metadata are in `lean/palomar/CriticalHeight/`. [Submission notes](SUBMISSION.md) state exactly which finite theorems the packet asks a verifier to check.

## Limits

The unrestricted insertion/deletion-rate question remains open in its meaningful noncollapsing regimes. This result does not infer the root, estimate an unknown substitution contrast, handle long-fragment events, or optimize the polynomial exponent. The Lean certificate still needs its continuous-time realization and global state-projection bridge for an end-to-end formal theorem.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI agents developed the proof draft, source review, Lean source, exact checks and packaging. No original-author endorsement or independent human peer review is claimed. Apache-2.0; see [LICENSE](LICENSE).

The comparator's `definition_names` list is intentionally empty. All model
definitions have concrete bodies, copied exactly into the independent Challenge
and Solution. That field is reserved for unspecified definition bodies; it is
not an inventory of ordinary definitions.
