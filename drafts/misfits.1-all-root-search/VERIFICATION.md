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
| Pinned Lean v4.37.0-rc1 and Mathlib | Build passed |
| Independent Comparator | All 22 targets accepted by Lean and NanoDa |
| Library and Solution dependency audit | 418 declarations use only permitted standard axioms |
| Manuscript PDF | Refreshed after verification and visually checked |
| Submission archive | Deterministic source-member manifest and byte-for-byte archive comparison passed; checksum in `submission.sha256` |

The README gives the commands for the finite checks. Run the following from the Lean project directory to reproduce the target checks.

```bash
lake build
lake env lean scripts/Audit.lean
PATH="$(lean --print-prefix)/bin:$PATH" lake env lake comparator --config=palomar/AllRootMisfits/comparator.json
```

## Formal verification boundary

The dependency checks allow `propext`, `Quot.sound` and `Classical.choice`. The independent Challenge contains deliberate proof holes, while all audited declarations belong to the proof library or Solution.

The mathematical targets use actual finite binary trees and ancestral assignments. Transport certificates prove optimality for every feasible integer flow. The all-root theorem proves the selected certified result is optimal over all enumerated root edges and every feasible flow. General OSM group semantics are credited to the published source, and the internal operation of the external transportation primitive is not assumed as a Lean axiom: only its verifiable output conditions enter the certificate theorem.

Human mathematical review, publication-priority assessment, and external submission remain pending.
