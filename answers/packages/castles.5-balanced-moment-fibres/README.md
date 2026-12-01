# Complete first-moment fibres for balanced species-tree quartets

**Question:** `castles.5` (Tabatabaee, Zhang, Warnow and Mirarab, 2023).
**Status:** a partial answer to the original identifiability question; complete
characterization of the positive balanced-quartet conditional-mean fibres.

The ten CASTLES conditional branch-length means do not identify the five
substitution-unit species-tree lengths. This package gives an explicit one-variable
description of every positive balanced parameter set with prescribed means.
Every positive parameter point belongs to an open interval of such a fibre.
Adding unrooted gene-topology probabilities does not help: the means already
determine those probabilities.

A fully positive pair has identical means and different unrooted internal lengths,
`20.794415416798…` and `27.395289288415…`. These values can be uniformly scaled.
The package also characterizes **all** identifiable linear length contrasts:
their coefficients satisfy `wI = wA + wB = wC + wD`. Cross-cherry path lengths
span this space. No internal-length population-moment inverse exists on the full
positive balanced model.

## Read and reproduce

- [Paper](docs/paper.pdf) and [LaTeX](docs/paper.tex).
- [Exact model definitions](lean/BalancedMoments/Defs.lean).
- [Complete fibre and local ambiguity](lean/BalancedMoments/Fibres.lean).
- [Positive counterexample and all linear contrasts](lean/BalancedMoments/Lengths.lean).
- [Scope and source record](docs/SCOPE.md).
- [Palomar instructions](SUBMISSION.md).

```sh
python checks/verify.py
python checks/fibre.py checks/example.json 0.5 0.25
python lean/scripts/sync_submission.py --check
python checks/package.py --check
python checks/verify_package.py
```

The independent symbolic checker builds two cherry populations and enumerates
all **25** Kingman merger histories above their root. It suppresses the actual
degree-two gene-tree root, then verifies the ten conditional means identically.
It independently checks every inverse equation, three positive witness pairs,
and 96 local fibre perturbations. The sensitivity calculator is a floating-point
prototype; its output is not a statistical confidence interval.

## Verification boundary

The pinned Lean build and all **19 original targets** pass. The complete import-all audit checks **402 public, private and generated declarations** using only the standard axioms. Actual **con-ron verifies 16,481 exported declarations**; **NanoDa and Lean** also accept. All original model equations, theorem headers, pins and mathematical proof routes are preserved. [Current audit](docs/AUDIT.md) · [Measured receipt](checks/root-verification.json) · [Source fidelity](checks/source-fidelity.json). The original question remains **Partial**. No external submission or acceptance is claimed.

The paper and Lean start from the original, explicitly stated balanced MSC moment
formulas. Their continuous-time coalescent derivation is cited published background;
the independent literal-history calculation checks it again. The complete fibre,
positivity, counterexample, and coefficient classification are proved from those
formulas with matching assumptions. Full metric-distribution identifiability,
higher-moment recovery, caterpillar fibres and larger-tree inference remain open
in this package. There is no claim that the two witnesses have the same full
gene-tree distribution.

## Layout and attribution

The directory follows `fischer2025-perfect.3-fixing-taxon-extremum`: paper in
`docs/`, proof project and standalone Challenge/Solution in `lean/`, independent
checks in `checks/`, and a reproducible submission archive with checksums.
Lean and Mathlib are pinned to `v4.37.0-rc1`, with Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8` in the manifest.

The-Anh Vu-Le directed this work. OpenAI Codex developed the arguments, Lean
drafts, computations and manuscript. Independent human review is pending.
The package has been prepared for Palomar; it has not been submitted.

License: Apache-2.0, as in the parent repository.
