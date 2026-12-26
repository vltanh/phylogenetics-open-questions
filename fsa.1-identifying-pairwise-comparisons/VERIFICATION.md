# Verification record

Date: 2026-11-30. **No Lean compiler was invoked.** “Source-reviewed” below means mathematical and API inspection, not kernel acceptance.

## Executed exact checks

| Check | Observed result |
|---|---|
| `python checks/independent_uniqueness.py` | **PASS:** 207 valid homology partitions, 1,906 observation classes, every query graph for eight small length profiles. |
| `python checks/verify.py` | **PASS:** 71 literal graph reductions, 1,068 cover subsets, 2,624 arbitrary actual query graphs, 499 ambiguity witnesses. |
| `python checks/source_check.py` | **PASS:** independent interfaces current, 10 proof files free of admissions/new axioms/native shortcuts, 33 selected targets, nine immutable dependency revisions, official v0.4 metadata valid. |
| `pdflatex` paper build and visual review | **PASS:** six-page PDF; final page renders reviewed by a second agent, references resolved, no clipping or overfull-box warning. |
| Submission archive validation | `checks/package.py --check` verifies the full member list, ZIP CRC, every source byte, source SHA-256 manifest and outer archive digest. |

The independent uniqueness checker was written by a second agent before importing the implementation. It enumerates all valid homology partitions, groups them by exact observations and compares the criterion with the **actual number of consistent alternatives**. Length profiles are `(0,0,0)`, `(1,1,1)`, `(2,1,1)`, `(2,2,1)`, `(2,2,2)`, `(3,2,1)`, `(1,1,1,1)` and `(2,1,1,1)`.

The reduction checker constructs literal residues with within-row positions for every nonempty simple labelled graph on two, three or four vertices. It checks column and residue counts, column occupancy, guard count and intrinsic chain order; all source-cover subsets; all query subsets for the smallest case; seeded arbitrary query sets for larger cases; and omission of each forced pair from an otherwise complete query graph. It also verifies every returned ambiguity witness and the greedy selector's output. Query sets are not restricted to intended construction edges. Inconsistent negative observations and cyclic row orders are rejected in explicit cases.

Finite checks do not establish the infinite theorem, and random query sampling is distinguished from exhaustive enumeration.

## Source and proof review

The authoring agent checked the concrete split/merge proof, incidence representation, adjacent-column chain construction, forced-pair/triangle criterion and exact budget reduction. A second agent independently checked those arguments, wrote and reviewed `Cost.lean`, and reviewed the draft paper. Its review identified a potentially overbroad rewrite in `expanded_adjacent`; the witness-preserving simplification was substituted before final interface generation. A third agent then independently reviewed `Cost`, `Incidence`, `Guards`, `Reduction`, the paper and this coverage boundary, finding no further issue; it specifically checked finite incidence instances, proper query pairs and the cost lower bound.

Pinned Mathlib source inspection covered the finite supremum bound (`Finset.le_sup`), finite subtype instances for incidence residues, finset image cardinality/disjoint-union APIs, and arithmetic simplification used in the draft. This reduces obvious API risk but does not replace elaboration. All agents operate within the same research session; no human peer review is claimed.

## Independent interfaces and trust boundaries

`lean/scripts/sync_palomar.py --check` reconstructs both Palomar environments from the library and compares the complete bytes. Challenge contains copied concrete definitions and 33 selected theorem signatures with intentional holes. Solution is the full source replay under the same namespace. Both import only Mathlib. The source scanner checks every library module and Solution, including proof-bearing definitions.

The supplied official schema is [formalization.yaml v0.4](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json). Its required project/source/automation/review fields are filled. Metadata explicitly records the partial scope and uncompiled status.

Not performed: Lean elaboration, kernel verification, executed `#print axioms`, Comparator, NanoDa, formal Python refinement, formal complexity-class infrastructure, external submission or human publication-priority review. The permitted standard axiom list is a configuration, not an observed dependency report. See COVERAGE.md for paper-level counting and algorithmic background not separately encoded as Lean declarations.

## Reproduction

Use the commands in README.md. The finite checkers require Python 3.10 or newer and only its standard library. Static schema checking additionally uses the versions in `checks/requirements.txt`. Lean/Mathlib dependencies are pinned in `lean/lean-toolchain` and `lean/lake-manifest.json` for later compiler verification.
