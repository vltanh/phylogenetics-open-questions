# Verification record

**Status: Partial.** The high-probability obstruction is proved for trees built from balanced pendant quartets. The original arbitrary-tree statement remains open.

Status: source-reviewed uncompiled research draft, 29 November 2026.

## Completed

- Derived the 16-pattern Fitch table, the grafting identity and the exact
  three-column event before writing the probability proof.
- Used actual tree syntax, leaf multisets, binary characters and finite uniform
  sample spaces. Global MP quantifies over every binary competitor with the same
  leaf multiset; it is not replaced by optimality inside the local family.
- Matched all 20 library / independent Challenge / Solution theorem signatures.
- Checked that all Challenge definitions are byte-identical to the source block.
- Scanned implementations and Solution for proof holes, custom axioms and
  `native_decide`; none occur. Challenge placeholders are intentional.
- Independent exact checks passed:
  - 48 quartet pattern/tree cases against explicit internal-state minimization;
  - all 4096 three-column blocks, 4080 safe and 8 unsafe per wrong pairing;
  - 2304 eight-taxon pattern/rearrangement score identities;
  - four full internal-split graph constructions with 8, 12 or 16 taxa.
- Matched the observed-data local optimizer to the hidden-noise proof witness
  on all 4096 blocks; checked its family optimality and score certificate on all
  2304 eight-taxon pattern/rearrangement pairs. This Python reference program is
  not claimed to be extracted from Lean or kernel-verified.
- Built the five-page PDF twice, resolving all citations and cross-references.
  No overfull-box or undefined-reference warning remains. The PDF is rendered
  for page-by-page visual inspection.

## Integration review — 29 November 2026

A second research agent reviewed the Fitch locality argument, probability
cardinalities, full-split signal construction and relevant Mathlib APIs. A further
review checked the observed-data optimizer and its Python implementation; a final
explicit `zero_add` simplification was added to make the bridge robust.

The integrating agent reran the exact checks and all 20 statement-alignment checks,
validated the complete metadata manifest against the official v0.4 JSON schema,
and rendered and visually inspected every page of the final five-page PDF. The
final LaTeX log contains no overfull boxes or unresolved references.

## Not performed

No Lean compilation/elaboration, kernel axiom audit, Comparator or NanoDa run.
No external Palomar submission, acceptance, human proof review or exhaustive
novelty certification.

The finite `decide` proofs enumerate at most 4096 local blocks. They are ordinary
kernel-checkable proof terms when successfully elaborated; no native decision
axiom is used. Their actual compilation cost remains unmeasured.

## Mathematical and formal boundaries

Fitch correctness and the graph-theoretic full-split interpretation are explicit
cited background. The new theorem is formalized for the same Fitch definition
and the explicit canonical characters. Arbitrary macro characters are allowed;
choosing all backbone-edge split characters supplies the homoplasy-free
specialization. The target question remains **partial**, because arbitrary
original shapes and the disappearance of every original split are not proved.

## Explicit status revision

The continuation marks this question **Partial** in the README, manuscript and PR.
The mathematical statements and Lean source are unchanged. The PDF was rebuilt
and all rendered pages were inspected after adding the visible status label.
The archive was regenerated and checked byte-for-byte before publication.
