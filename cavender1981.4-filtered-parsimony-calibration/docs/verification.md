# Verification record

**Status: Partial.** The exact size is proved for the stated stationary, ascertained binary quartet model. The inaccessible original full text and the unproved strictly finite-edge supremum prevent a claim that the historical question is fully settled.

Status: **source-reviewed, uncompiled research draft**.

## Completed

- Derived the sharp `3 P(wrong) ≤ P(nonconstant)` inequality from the explicit
  five-edge stationary Markov law, including all endpoint retentions and frequencies.
- Independently checked the six-vertex graph distribution against connected-component
  coloring on 96 corner models. The 32 masks form classes of sizes `1,5,8,4,14`.
- Checked three interior parameter models by an independent random-cluster expansion.
- Evaluated the actual four hidden-state parsimony minimizations on all 16 binary
  patterns, for all three quartet topologies.
- Solved 27 exact finite adaptive Bellman problems through six characters and
  compared their maxima with the claimed binomial calibration.
- Checked exact binomial recurrences, critical thresholds and the calibration CLI.
- Matched shared definitions byte-for-byte and all **16** core/Challenge/Solution
  theorem signatures exactly. Scanned library and Solution for proof holes,
  custom axioms, unsafe definitions and native proof shortcuts: none found.
- The parent agent independently reviewed the concrete Markov inequality, the
  difference between selected-best error and a fixed comparison, and the conditional
  dependence boundary. A potentially recursively expanding simplifier step was
  replaced by an explicit finite sum-congruence argument.

Run `python3 checks/verify.py` and `python3 checks/source_audit.py` to reproduce
the non-Lean checks. These are meaningful independent checks, not verification
of every real parameter value or compiler acceptance.

## Not performed

Lean compilation/elaboration; kernel axiom audit; Comparator; NanoDa; external
Palomar submission; independent human review. A complete proof script is not a
certificate until elaborated and checked. The only supplied proof obligations
are the intentional `sorry` statements in the standalone Challenge.

## Integration review — 29 November 2026

A second research agent independently reviewed the Markov expansion, adaptive
tail induction, sharp parsimony witness and copied-character counterexample.
The integrating agent reran the exact checks and all 16 signature checks,
validated the metadata against the official v0.4 JSON schema, and built and
visually inspected all six PDF pages. The final LaTeX log contains no overfull
boxes or unresolved references. These checks leave the uncompiled status above
unchanged.

## Explicit status revision

The continuation marks this question **Partial** in the README, manuscript and PR.
The mathematical statements and Lean source are unchanged. The PDF was rebuilt
and all rendered pages were inspected after adding the visible status label.
The archive was regenerated and checked byte-for-byte before publication.
