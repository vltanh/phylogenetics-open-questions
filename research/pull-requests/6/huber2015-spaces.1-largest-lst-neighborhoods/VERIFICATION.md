# Verification record

## Reproducible proof check

Source commit: `e1a96f7f0106f5192b19156420f4f9a7956ee6d9`.

[Passing GitHub Actions job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46270227316/job/141369269741).

The complete library, standalone Challenge, and Solution built with Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All 5 selected Challenge/Solution targets passed sandboxed Comparator, including the independent NanoDa checker. Definition and statement synchronization checks passed. The axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`; the proof library and Solution contain no admitted proofs or custom axioms. The Challenge's 5 intentional theorem holes are not imported into the Solution.

Reproduction commands are in [README.md](README.md). The proof source has not changed since the passing commit; later packaging changes concern documentation and submission infrastructure.

## Independent checks

Explicit cactus graphs for n=4,...,100; actual distinct LST neighbors for the canonical examples n=4,...,18; 100 seeded general cacti. The exact deficit identity, sharp stability bound, and extremal numerical profiles passed.

The five-page manuscript was compiled and every rendered page was inspected for layout, equations, and references. These finite checks and visual reviews supplement the formal proof.

## Mathematical review and scope

A separate research agent reviewed the mathematical argument, source-question interpretation, and correspondence between the manuscript and the Lean declarations. The coordinating agent also reviewed the arguments. These are AI reviews; no human peer review or source-author endorsement is asserted.

The formal theorem optimizes the published LST count on concrete blob-tree codes. The graph/code correspondence and the published graph-neighborhood counting theorem are explicitly identified mathematical interpretation boundaries.

## Submission status

The repository-specific check above is distinct from Palomar's full mechanical preparation workflow. A clean snapshot containing these three developments and the repository license is used for that additional check, because unrelated legacy Lean files in the main repository do not all use the required module system. Exact submission paths and the pinned snapshot are recorded with the PR. No Palomar intake or registration has been performed.
