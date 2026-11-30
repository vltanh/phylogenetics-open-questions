# Palomar submission package

**Status: Partial.** The exact same-split dimension-reduction subproblem has a minimality obstruction; the broader speedup question remains open here. See [STATUS.md](STATUS.md).

Prepared for **`pomo.1`**, the exact-dimension-reduction part of the PoMo
speed question. The package has not been submitted.

| Field | Value |
| --- | --- |
| Title | Exact sampling ranks and a state-dimension obstruction for PoMo |
| Repository | `https://github.com/vltanh/phylogenetics-open-questions` |
| Project path | `pomo.1-exact-reduction/lean` |
| Challenge module | `PomoReduction.Challenge` |
| Solution module | `PomoReduction.Solution` |
| Comparator configuration | `palomar/PomoReduction/comparator.json` |
| Metadata | `palomar/PomoReduction/formalization.yaml` |
| Manuscript | `../docs/paper.pdf` |
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib commit | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Formal targets | 16 independently stated theorem signatures |
| Permitted axioms | `propext`, `Classical.choice`, `Quot.sound` |

## Current evidence

Source synchronization verifies that Challenge and Solution share all
16 target signatures, and that the Challenge definitions exactly match
the proof-library definitions. The Challenge imports only Mathlib. The
proof library contains no `sorry`, `admit` or added `axiom` declarations;
the Solution delegates to those proofs. Independent exact-rational
checks cover the full-word observation model, rank formula and selected
determinants. A second implementation also checks literal positive-edge
CTMC pruning numerically. The metadata validates against schema v0.4.

The manuscript's numbered statements have matching declarations. Its
application to positive PoMo trees cites finite-state pruning and
matrix-exponential facts as background; no formal graph or CTMC
development is claimed. The proof excludes exact reductions through
one separator on the same split. It does not exclude faster propagation
at the same dimension, approximate reductions or arbitrary alternative
topologies.

## Pending formal acceptance gates

Compilation was not required for the requested proof draft. No Lean
elaboration, kernel check, runtime axiom audit, Comparator execution or
NanoDa execution has been performed. The package is ready for those
checks; passing them must not be inferred from source review.

From the project path:

```sh
python3 scripts/sync_targets.py --check
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PomoReduction/comparator.json
```

The Comparator command requires its installed runner and sandbox
dependencies. `scripts/Audit.lean` reports dependencies for every numbered
paper result and checks all library declarations against the permitted
standard axioms. Record the resulting receipts and any elaboration
fixes before changing metadata to a kernel-verified status. The
deliberate Challenge holes are excluded from the proof-development
admission count.

No original author has been contacted, no endorsement is claimed, and
no independent human review has occurred. The selected result is an
original research draft whose novelty should receive specialist review.

## Archive integrity

`submission.zip` contains this complete question directory, including the paper,
checks, pinned Lean project, independent specifications and metadata.
`SUBMISSION_FILES.sha256` lists every payload file; `submission.zip.sha256`
records the archive digest. Verify or regenerate deterministically with:

```sh
python3 checks/package_submission.py --check
python3 checks/package_submission.py
```

These commands neither compile Lean nor contact Palomar. See
`docs/COORDINATOR_REVIEW.md` for the completed review and remaining gates.
