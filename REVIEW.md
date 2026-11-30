# Review receipt

## Independent mathematics and source review

The coordinating agent reviewed the general patching argument and independently
recomputed the fifteen five-taxon and 105 six-taxon profiles from literal
unrooted edge-subdivision trees, using shortest-path distances and the four-point
criterion. The arrays in the Lean definitions match those profiles exactly.
A separate enumeration of all triplewise-compatible single-hole tables found
15 on five taxa and 105 on six taxa, with no nonextendible or ambiguous table.
The two-hole six-taxon counterexample has 286 compatible triples, no full
extension, and maximum agreement 12 out of 13 entries.

A distinct research agent checked that each scope of at most six taxa has at
most one hole; unique five-completions therefore patch through the six-taxon
lemma. It also traced the generic certificate-soundness induction, where every
rejection checks a literal row constraint and every branch handles all three
digits. No semantic blocker was found. The coordinator separately reviewed the
O(n^5) reconstruction and the extraction of an incompatible observed triple
within the union of a failed five-scope and its chosen fill witness.

The quadratic-hole construction uses four tagged coordinate forms i, j, i+j,
i+2j. Every pair determines i and j; its Lean proof handles all six choices by
arithmetic and establishes the literal ground-set and hole cardinalities.

Review corrected an equality-direction issue in a taxon-set inclusion proof,
made needed definitions public/exposed under Lean's module system, and removed
any suggestion that six-taxon triple checks constitute a strict logical
weakening of triplewise compatibility. The graph/table equivalence is explicitly
cited background, not an added axiom or an implicit redefinition of graph trees.

## Executable, metadata and visual checks

`checks/verification.json` records 22 exact pruning certificates, all 405
one-hole five-table assignments, 1,575 six-tree/deletion cases, 3,150 corrupted
six-table cases checked against all 105 trees, all 286 counterexample triples,
and 60 reconstructed larger trees on 7–12 taxa.

The source audit checks the independent shared definitions and all twelve
Challenge/Solution theorem targets, module headers, file limits and absence of
proof admissions/custom axioms in the library and Solution. Metadata is checked
against the included official v0.4 schema and the additional Palomar provenance
rules. The five-page PDF is rendered and visually reviewed before publication.

## Remaining validation

This is a complete, source-reviewed **uncompiled draft**. No Lean elaboration,
kernel dependency-axiom audit, Comparator/NanoDa run, Palomar submission or human
expert review is claimed. Source and finite checks do not establish kernel
acceptance. The graph/table characterization, implementation extraction and
machine-cost analysis have the boundaries stated in the paper and metadata.
Historical priority remains unestablished; broader missing-pattern classification
is still open. The new positive class is recorded as a partial advance.
