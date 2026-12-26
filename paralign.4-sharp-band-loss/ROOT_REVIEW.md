# Coordinating-agent review

## Mathematical review

The reviewer independently checked the literal affine-state model, both potential
inequalities, the arbitrary-start upper bound, the attaining block paths, and the
inverse target comparison. The parameters are fixed within each family: match +1,
mismatch -R, gap opening R-1, extension 1; R >= 2. A span w means w+1 consecutive
diagonals. Optimizing over all translations is explicit, so this is not a result
about a poorly chosen band center.

The manuscript and Lean use the same finite statements. The source review found
no assumed upper bound, unproved existence hypothesis replacing the witness, or
fixed input-size restriction. The paper does not claim a general computational
lower bound or empirical biological sensitivity result.

## Independent recurrence check

A separate H/I/J affine local-alignment dynamic program, written by the
coordinating agent without using the potential formulas, checked R=3 and k=1..9.
For each k it tried every translated band at widths 0..2k. All **99 best-band
cases and nine unrestricted optima** agreed with the claimed formulas. This was
in addition to the checked-in implementation and independent literal-path
checks. These finite checks do not prove the unrestricted theorem.

## Source and novelty review

Rognes (2001), DOI 10.1093/nar/29.7.1647, was independently read. The proposed
band restriction concerns the final local-alignment stage. Existing band
algorithms and optimality tests are credited in the manuscript. The exact
periodic-family formula is offered for review; exhaustive publication priority
is not certified.

## Formal and submission status

The review is mathematical and textual. Lean compilation, kernel checking,
runtime axiom inspection, Comparator, NanoDa, and external submission were not
performed. A source-level absence of proof admissions is not a kernel proof.
Metadata, source synchronization, rendering, and archive verification are
recorded in the package's final verification notes.

## Final package review

The coordinating agent inspected every rendered page of the five-page paper,
including the final changed theorem-correspondence page. Source synchronization
passed for 18 targets, with identical definitions and theorem headers
and a full proof replay in the independent Solution namespace. The source scan
found no admissions or added axioms in the proof files or Solution.

Metadata passed the official formalization.yaml v0.4 JSON schema at
`99c678e569c7c4c0772db297c5ddd5e4c9b6322e` and the current Palomar
`load_formalization_metadata` contract at
`351a8fde2398f75215fc3e4ada37061d0ef4f151`. Human attribution and automation
provenance are separated; the original-proof source has relationship `other`.
The standalone archive includes the repository license. Its payload and checksum
were rebuilt after these notes and checked against the final source. These are
source and packaging checks; the unexecuted formal gates listed above remain
unexecuted.

## Cross-review

Another research agent independently read all four Lean modules and the paper.
The dependent induction for walk concatenation, literal pair/insertion witness
construction, all intermediate strip vertices, arbitrary local endpoints, and
existential range over every integer band translation were checked. Both
potentials cover every operation and previous gap mode. The exact optima,
minimum span, rational retained fraction, and reciprocal obstruction agree
with the paper's quantifiers. No concrete source defect was identified. This
additional review did not compile or kernel-check Lean.
