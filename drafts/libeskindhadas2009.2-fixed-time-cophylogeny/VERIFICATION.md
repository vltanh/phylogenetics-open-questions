# Verification record

Date: 2026-11-30.

## Performed

- Read the original model and checked that singleton time windows, endpoint
  codivergence, single-child no-switch, reticulation stacks and many-to-one
  tip maps are admissible.
- Checked both directions of the graph-colouring reduction, the uniqueness
  of its extension to a full association map and the absence of switching.
- Wrote literal host and parasite graphs, checked strict time inequalities,
  unique root, all binary degree types, distinct arcs and contemporaneous
  tips in an independent Python implementation.
- Generic local-event CSP enumeration agrees with independent three-colour
  enumeration on **264** simple minimum-degree-two graphs through five
  vertices, totalling **2,886** association maps, and eight cycle/wheel cases
  on six through nine vertices. See `checks/results.json`.
- Source-reviewed the explicit cardinality theorem for actual vertices with
  exactly two `PArc` predecessors: there are precisely `3*n`. It uses
  `parents_spec` and `parents_nodup` to relate graph indegree to parent-list length.
- Canonical independent definition copies and **19** Challenge/Solution
  theorem headers match; no proof-bearing source contains `sorry`, `admit`,
  extra `axiom` declarations or `native_decide`.
- Five manuscript pages rendered and visually inspected; no clipped text,
  overlapping material or unresolved citations remain.
- Submission archive is regenerated deterministically and compared
  byte-for-byte against its included source files.

## Pinned Lean verification

The pinned build passed for all library and Palomar targets. Comparator
accepted all 19 original targets in both Lean and NanoDa. The enforcing audit
checked 353 library and Solution declarations and found only `propext`,
`Classical.choice` and `Quot.sound`.

Integration supplied computational decidability for the finite host rules and
repaired finite-index and list-membership elaboration. Three internal helper
statements now spell out their existing parasite-node type parameters. The
19 comparison targets retain their original signatures. Explicit Fin
constructors and standard bound proofs make the copied model definitions
independent of compiler-generated proof names.

## Formal boundary

The Lean draft proves a concrete mathematical reduction on ordered incidence
presentations of four-regular graphs, including literal graph adjacency and
source event semantics. The familiar NP-completeness of three-colourability
and its polynomial-time reduction interpretation are cited in the manuscript;
no Turing-machine complexity formalization is claimed. The executable Python
constructor is not extracted from Lean.
