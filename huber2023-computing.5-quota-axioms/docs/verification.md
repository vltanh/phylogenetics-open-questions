# Verification and theorem correspondence

## Mathematical scope

The paper's set-pair definitions and NC1–NC5 clauses are exactly `Defs.lean`; `PairOK` explicitly means exactly one of the four alternatives. The finite taxon type can be relabelled as `Fin n`. Rational weights may vanish and must sum to one. All selection inequalities are strict.

| Paper | Lean | Proof correspondence |
|---|---|---|
| Theorem 1, sufficiency | `consensus_compatible` | Common supporting voters transfer the pair and triple axioms; support monotonicity transfers dependencies. |
| Theorem 1, exact region | `universal_iff` | The same sufficiency and three literal four-taxon witness families. |
| Corollary 2 | `published_lemma_counterexample` | Literal distinct systems, support exactly 3/4, violated NC3. |
| Corollary 2 inputs | `distinctProfile_ok`, `distinctProfile_injective`, `quarters_ok` | Direct finite proofs that all four inputs are different, compatible, and equally weighted. |
| Theorem 3 | `canonical_repairs` | Least stem closure and greatest deletion repair, both proved compatible by the same support bounds. |

The additional graph/encoding interpretation uses the published Theorem 12. It is an explicit cited prerequisite. There is no custom Lean axiom for that theorem. The Python implementation and runtime are described and checked, not formally refined into executable Lean.

## Executed independent checks

`python checks/verify.py` passed:

- Four distinct graph encodings computed independently by reachability and vertex deletion.
- 126 invalid-quota witnesses spanning all three forbidden regions on a denominator-12 grid.
- 2,880 compatible weighted-profile/quota cases, including zero weights and exact thresholds.
- 125,041 comparisons against enumerated deletions and additions, verifying greatest/least repair behavior on the checked instances.

`checks/results.json` records the deterministic run. These checks support, rather than prove, the universal statements.

## Formal status

The proof library and Solution contain complete source drafts, with no `sorry`, `admit`, custom `axiom`, or native-evaluation shortcut. Challenge holes are intentional. Challenge definitions are copied from the real definitions, target headers match Solution, and the package pins Lean and Mathlib.

**Lean compilation was not run.** Kernel acceptance, an executed axiom audit, Comparator, and NanoDa are not claimed. The included audit commands are for the recipient's later verification stage. Metadata records this distinction. A package source audit verifies files and interfaces, not Lean elaboration.

PDF: four-page manuscript built twice with LaTeX; all four rendered pages were visually inspected. The independent source review is recorded in `review.md`. No external Palomar submission has been made.
