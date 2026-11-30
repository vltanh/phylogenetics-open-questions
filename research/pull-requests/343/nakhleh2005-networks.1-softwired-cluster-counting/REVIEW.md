# Independent review record

Review date: 29 November 2026 (America/Chicago). Reviewers are AI agents, not human referees.

The coordinating agent independently checked the construction and reduction and read the
literal graph, path, counting, amplification, structural and contraction proof sources.
Two other research agents independently reviewed the final paper and the formal boundary.

The review checked:

- The original source's proper edge-cluster convention and the separate root-inclusive variant.
- Simplicity, binary degrees, tree-child status, temporal labels, acyclicity, no shortcuts,
  contemporaneous leaves and reticulation depth at most two.
- Completeness and disjointness of the two anchored cluster families, the variable-marker
  families and edge singletons; suffix positions do not introduce extra clusters.
- The triangle cut score, exactly two top assignments per independent set, parallel-occurrence
  replication, strict lower-digit bound and final denominator `2^(2km+2)`.
- Isolated vertices, zero edges and the empty independent-set source graph.
- Polynomial construction/output bit length, the precise Turing-reduction convention,
  and published tree-child cluster membership for restricted #P-completeness.
- Actual switching reachability in Lean and the full family equality under explicit unary
  contraction. The finite iteration into the compact binary network remains a stated prose
  application, not an assumed graph realization inside the counting theorem.
- The absence of any unrestricted #P-membership claim.

The review prompted a substantive formal improvement: a local unary-descendant lemma was
supplemented by explicit contraction, two-way path transfer and equality of the entire cluster
family. The paper's compact-graph interpretation was clarified. Two typographical errors in
the decoder exponent and theorem-map lemma numbers were fixed. No mathematical blocker was found.

The main checker passed 86 network instances, 48,238 switchings and 1,100 independent-set
reductions. A separately written reviewer oracle, `checks/independent_review.py`, passed 80
simple/multigraph constructions, including parallel edges and isolated vertices, with independent
all-switching cluster unions, degree checks, DAG checks, tree-child checks and shortcut checks.
This second oracle uses the root-inclusive convention and explicitly compares the paper's count
plus one. Neither finite test suite replaces the arbitrary-size mathematical proof.

The six-page final PDF was rendered and visually inspected. A table-spacing issue was corrected;
the final TeX log has no unresolved references, warnings or overfull boxes.

**Lean verification is source-level only.** No compilation, elaboration, kernel replay, runtime
axiom audit, Comparator or NanoDa run is claimed. The proof library has complete proof scripts
without added axioms or admissions; elaboration fixes may still be required. The exact boundaries
are recorded in `PROOF_SCOPE.md`. Overall catalogue status remains **Partial**.
