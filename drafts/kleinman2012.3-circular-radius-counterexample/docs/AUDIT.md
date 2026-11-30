# Mathematical, source and package audit

Review date: 29 November 2026 (America/Chicago).

## Mathematical checks

The research agent's exact checker reconstructs the complete permutation
orbit and all Hamilton tours directly. An independent coordinating-agent
calculation separately regenerated all 30 systems, all 12 unoriented tours,
and the two compatible tours per system. It reproduced both distinguished
coefficient arrays and every one of the 870 ordered-pair radius comparisons.
All gaps on true splits are nonnegative, all norms are positive, and the
minimum signal/L1 ratio is exactly one third. Minimum directed split
difference is one.

The two weighted source metrics were independently recomputed from their
split weights. Both minimum weights are one, their infinity-norm separation
is two thirds, and the midpoint is a strict metric. The source-independent
obstruction therefore applies to every deterministic exact-support recovery
rule. It does not depend on a choice of score or tie-breaking rule.

The generic radius proof uses the real cone inequality for sufficiency and
an explicit sign-noise input for necessity. Its statement explicitly permits
arbitrary real coordinate arrays. The concrete obstruction is separately
verified inside the strict-metric domain. Neither result assumes a desired
radius or a finite list of sampled edge lengths.

## Source and manuscript alignment

The complete family is defined as an actual permutation orbit. A separate
closed check proves that the 30-element indexing table enumerates that orbit
exactly and without duplicates. Tours arise from all permutations; the
canonical coefficients are defined from the actual compatible-tour sets.
The coefficient table is verified against these definitions before use.

The manuscript and proof source use the same minimum over all positive
split weights and the same exact-support reconstruction target. The known
neighbor-net compatible-order guarantee is distinguished explicitly.
The paper's coefficient formula is formalized as equivalent all-pair ratio
inequalities. The cyclic-family statements, strict metric midpoint, exact
scores and universal upper bound have corresponding declarations.

Source review identified a required noncomputability annotation for real
comparison in the sign function. A correctly scoped noncomputable section
now covers the definitions, without making the finite definitions opaque.
The generic real inequality explicitly multiplies the certificate by the
positive minimum weight before concluding the score gap.

## Package checks

The static audit passes: eight identical Challenge/Solution signatures,
matching Comparator targets, a byte-for-byte copy of the complete definitions,
and no proof holes or added axioms in the solution library. Intentional
placeholders occur only in the independent Challenge. Finite declarations
use ordinary `decide`, not `native_decide` or unsafe code.
Registry metadata validates against the formalization.yaml v0.4 schema.

Exact Python replay passed, including 450 normalized split comparisons,
870 ordered-pair certificates, 3,600 permutation/system comparisons, the
strict metric inequalities, and the midpoint's global minimum of 37/4.
The six-page PDF was built successfully and every page visually inspected.

## Verification boundary

Lean elaboration, kernel verification, the executable axiom audit, and the
Palomar Comparator have **not** been run. Finite reduction time and memory
requirements are unmeasured. These are source-reviewed proof drafts, not a
claim of completed machine verification. No external submission or human
peer review is claimed. Bibliographic priority remains subject to independent
confirmation. The larger-taxon pattern is only a research checkpoint.
