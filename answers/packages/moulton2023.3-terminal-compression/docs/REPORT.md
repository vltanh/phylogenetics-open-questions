# Verification scope

The executable checks compare the original and compressed apex augmentations for rooted DAGs. The rotation verifier checks connectedness, dart coverage and the Euler characteristic. Complete rotation enumeration for the examples with mixed incidences, a unary root and a reticulate sink exercises both transport directions, including mirror reversal. The certificate tests check a Kuratowski obstruction and use integer orientations to check the reference drawing segments.

| Manuscript argument | Lean declaration |
| --- | --- |
| Eligible endpoints share a representative | `eligible_heads_eq` |
| A class keeps the hardwired cluster of each original vertex | `cluster_at_representative` |
| The hardwired cluster family is unchanged | `cluster_preservation` |
| The root and named sinks have distinct classes when there are at least two sinks | `terminal_classes_injective` |
| The projected apex list keeps the corresponding terminal representatives in order | `project_apex_order` |
| The local split and splice identities preserve the rim and endpoint rotations | `splice_lift`, `lift_splice_endpoint` |

The graph-theoretic bimodality lemma, global spherical rotation bijection, terminal-planarity equivalence, normal-network pyramid criterion and drawing construction are manuscript results. The apex-list theorem uses a certified spherical input rotation to read the list of input neighbors and its distinctness. It proves a list statement for the projected apex. The global topological proof supplies the spherical embedding.
