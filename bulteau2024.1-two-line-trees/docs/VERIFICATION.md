# Verification record

**Claimed result; source-reviewed and uncompiled Lean draft.**

## Mathematical checks

The authoring agent derived the full arbitrary-order compression proof. The parent independently reviewed the closed interval argument, terminal-cherry treatment, singleton root marker case, and exact constructive attainment. Both read the May 2026 primary restatement of `h = h_tc` and the AAF characterization. The source's semibinary-reticulation convention is handled by the optimum sandwich described in the paper.

Independent exact Python checks (`python checks/verify.py`) passed:

| Check | Count |
|---|---:|
| Literal nested-tree restrictions versus the LIS algorithm | 313 instances |
| Exhaustive set-partition AAF optimization using actual connecting subgraphs | 32 instances |
| Feasible literal AAFs examined | 594 |
| Exhaustive taxon-priority LTS/SCS optima | 180 instances |
| Large witness checks | 100, 1,000, and 10,000 taxa |

These are implementation/convention checks, not a finite substitute for the proof. The printed check counts are reproducible with a fixed seed.

## Lean source review

The code contains explicit finite-component and interval definitions, source proof bodies for every theorem, and a constructive singleton-completion witness. It does not replace network optimization by assuming the desired value. `two_line_optimum` has both universal lower bound and attained upper bound.

The parent reviewed the finite interval/attainment structure. The authoring agent checked the theorem interfaces and inspected Mathlib source for the finite-supremum, disjoint-union, erase-cardinality, and set operations used. The nonexistent `Finset.biUnion_const` shortcut was removed during that review and replaced by a direct membership proof. All final source targets are synchronized with the standalone Palomar modules.

A separate research agent also reviewed the four source modules and checked the pinned Mathlib signatures for the finite supremum and cardinality lemmas. That review identified the single-real-taxon boundary: `two_line_optimum` starts at two real taxa. The explicit `mast_singleton` and `singleton_two_line_optimum` proofs now cover the remaining case, matching the paper's nonempty-input theorem. They construct the one-block forest on the root marker and the single real taxon, and prove its cost is zero. No compilation was performed during this review.

The paper-to-Lean scope is exact for the finite spine theorems and eligible-prefix score formula. The explicit graphical interpretation of a spine interval and the two previously published general network theorems remain paper-level inputs. Python/patience-sorting operational semantics and word-RAM cost are not formalized.

## Artifact checks

`checks/audit_package.py` verifies exact theorem-signature correspondence, all Palomar target names, no source/Solution admissions, intentional Challenge holes, current official v0.4 metadata schema, and generated-module freshness. The manuscript is built by LaTeX and visually inspected after rendering. `checks/build_submission.py` verifies byte-for-byte equality of archived and local files and records deterministic hashes.

## Not performed

Lean compilation, kernel replay, runtime axiom dependency inspection, Comparator, NanoDa, human peer review, external Palomar submission, and author endorsement have not been performed. This document reports source and mathematical review only.
