# Verification record

## Mathematical and source review

The coordinating agent and a second research agent independently reviewed the concrete tree semantics, directional recursion, root-invariant score, exact individual-root formula, transport duality, common-root criterion, sensitivity bound, and manuscript correspondence. The second agent checked relevant API names against the pinned Mathlib source. Review corrected the distinction between real transported mass and augmented mass in capacity-mode runtime accounting.

The implementation was also adjusted after review to remove copied root-path strings and tuple keys from the traversal. Postorder value stacks and append-only preorder output now provide the stated linear traversal in the fixed-alphabet operation model. The formal resource theorem remains explicitly a count of summary merges.

## Executed checks

| Check | Result |
|---|---|
| Cached traversal against independently constructed literal rerootings | 364 characters and 2,108 rooted cases passed |
| Direct ancestral-state enumeration, written independently of the solver | 3,840 four-state quartet root cases; 245,760 internal assignments passed |
| Exact `5n−8` merge count | Six shapes/sizes, including a 5,000-taxon caterpillar, passed |
| Capacity min-cost flow against exhaustive feasible-flow enumeration | 500 seeded 2×3 problems, including zero margins, passed |
| Large capacities | Total mass 2,000,000,000, optimum 3,000,000,000 in two augmentations, exact dual certificate passed |
| Destination-capacity mode | One real unit and one billion unused slots, zero-cost slack row and certificates passed |
| Common-root obstruction | Root costs `[4,3,3,4,4]`, optimum 3, independent-root lower bound 2 |
| Sharp mass sensitivity | Masses 0, 1, 2, 7, and 1,000,000,000 passed |
| Absent-zero correction | `AAAA → CCCC` has unrooted score 0 and root optimum 1 at every edge |
| Certificate tampering | Modified dual potential rejected |
| Source synchronization | 22 Challenge/Solution headers and independent shared definitions match exactly |
| Static source guards | Every Lean file has a module header; no admissions or added axioms in proof modules/Solution; Challenge limits respected |
| Submission metadata | Validated against the official v0.4 schema |
| Manuscript PDF | Five pages, compiled twice without warnings; every page rendered and visually inspected by an independent agent |
| Submission archive | Deterministic source-member manifest and byte-for-byte archive comparison passed; checksum in `submission.sha256` |

Commands are in the README. These finite checks test concrete risks; they are not substitutes for the general proofs.

## Formal verification boundary

The Lean sources are uncompiled, as permitted by the request. No successful elaboration, kernel check, runtime axiom audit, Comparator or NanoDa execution is claimed. The intended standard axiom allowance is `propext`, `Quot.sound`, and `Classical.choice`; the actual dependency inventory must be checked by the supplied audit module during submission validation.

The mathematical targets use actual finite binary trees and ancestral assignments. Transport certificates prove optimality for every feasible integer flow. The all-root theorem proves the selected certified result is optimal over all enumerated root edges and every feasible flow. General OSM group semantics are credited to the published source, and the internal operation of the external transportation primitive is not assumed as a Lean axiom: only its verifiable output conditions enter the certificate theorem.

Human mathematical review, publication-priority assessment, and external submission remain pending.
