# Independent review record

Review date: 29 November 2026 (America/Chicago). The reviewers are AI agents, not human referees.

The coordinating agent and a separate structure agent independently read the paper, sampler,
Lean definitions and proof sources. The structure reviewer compared the word conditions,
recurrence and code fibres with Chang et al.'s primary text, Definition 3.1, Theorem 3.4 and
Proposition 3.7. The reviews checked:

- Equivalence of the published prefix condition and the two occurrence-order chains.
- Suffix deletion/insertion, the binomial interleaving factor and inverse rank operations.
- The actual DAG decoder, its continuation-path inverse, component ordering and rigidity.
- Exactly `2^(n-k-1)` code fibres and the necessary `2^k` correction across reticulation counts.
- Rational activity weights, boundary cases, fixed-indegree costs and actual implementation costs.
- The concrete finite record specification, fibre cardinality proof, exact rational masses,
  mixture identities, and the explicit unformalized graph/program interface.
- Relevant pinned Mathlib cardinality and finite-product equivalence signatures.

The component-DAG argument was strengthened: cross arcs enter component starts, so a cycle
of components would lift to a directed cycle of the original network. The decoder's unnecessary
sorting was removed. Activity-dependent bit and random-bit costs were made explicit. A final
source correction marks the `Nat.card`-based point-mass definition `noncomputable`.

The writing agent reran independent checks after the decoder change: 10,202 literal word ranks,
80,337 codes, 68,655 graph classes with every predicted fibre size, 993 inverse graph encodings,
28 independently enumerated raw DAG classes, 272 larger round trips and 420 exact mixture
identities. All four PDF pages were rendered and visually inspected, with no clipping/overflow.

No mathematical blocker was found. This is **partial formal coverage and source review**,
not full formal verification of the graph sampler. Challenge, Solution and canonical target
signatures and copied definitions are checked by source. All ten targets passed the pinned build, axiom inspection
and default Lean Comparator in the integration review. NanoDa remains pending. The exact
paper-to-Lean correspondence and published bridge are in `PROOF_SCOPE.md`.
