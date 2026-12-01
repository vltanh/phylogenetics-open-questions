# Verification record

## What was executed

`python3 checks/verify.py` uses exact rational arithmetic and independently
enumerated definitions, rather than comparing the implementation to itself.
The recorded output is [checks/results.json](checks/results.json).

| Check | Count |
|---|---:|
| Weighted path ensembles | 6,710 |
| Complete path probabilities | 71,680 |
| Distinguishing continuation witnesses | 4,799 |
| Independent mutation-channel comparisons | 2,364 |
| Nonzero 2×3 merge tables with entries 0, 1, 2 | 728 |
| Finite null-calibration cases | 3,125 |
| Diamond family sizes | 12 |
| Long-path vertices | 5,002 |
| Invalid inputs rejected | 3 |

The ensemble suite exhausts all nonzero 0/1/2 weight assignments to the eight
increasing paths on three vertices and includes 150 seeded weighted DAG
ensembles. It compares canonical output probabilities to the original weighted
records; computes minimum states independently from full normalized suffix
distributions; and checks that the no-split diagnostic holds exactly when the
node-marginal generator agrees on all complete paths. Witness probabilities
are independently evaluated as suffix-prefix or exact-suffix events.

Channel checks enumerate deletion masks and emission products directly and
check total output probability, including deletion 0, 1/3 and 1. The long case
tests iterative construction and witness descent. Empty and duplicate records
occur in the exhaustive cases. The root reviewer also ran a separate exhaustive
546-ensemble diamond audit, recorded in [ROOT_REVIEW.md](ROOT_REVIEW.md).

`python3 checks/audit.py` checks generated-source identity, all 54 targets,
Challenge size/import restrictions, absence of proof admissions/custom axioms
outside Challenge, the pinned manifest, and metadata against the vendored
official v0.4 schema. This source audit never invokes Lean.

The paper was built with pdfLaTeX and all five rendered pages were visually
reviewed. The final minor scope wording and mapping changes were rebuilt.

## Source proof review

The mathematical arguments were checked against the paper, and relevant
Mathlib APIs were read at pinned commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. A separate agent reviewed
`boundedWords`, the original finite path law, stopping, zero child mass,
canonical variable-length generation, and the normalized-derivative
congruence. It found the construction mathematically sound; its suggestion to
state the derivative result directly for list laws was incorporated.

The root review checked that local table factorization was not substituted for
the global empirical-path claim. The source now includes an explicit generator
and a theorem identifying its full output law with the original path mixture.
Minimum-state scope is deterministic and original-vertex-preserving.

## What was not executed

Lean compilation, kernel proof checking, `#print axioms`, Comparator and NanoDa
were deliberately not run. The code is a **source-reviewed proof draft**, not
a kernel-certified result. The Solution has no proof holes or custom axioms in
source; actual elaboration and axiom dependencies remain to be verified later.
The prepared audit commands and Comparator files are in the submission package.

The finite checks do not prove arbitrary-size claims or program refinement.
They provide independent evidence for the implementation and expose boundary
cases. No biological accuracy or power experiment was performed.
