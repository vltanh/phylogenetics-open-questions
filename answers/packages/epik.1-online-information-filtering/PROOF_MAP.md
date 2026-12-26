# Paper-to-Lean proof correspondence and verification boundary

The paper has five numbered mathematical results. The canonical Lean draft and an independently copied Challenge/Solution have 15 matching targets. No Lean compilation or kernel check was executed.

| Paper statement | Lean targets | Status |
|---|---|---|
| Lemma 1: prefix boxes | `wordProbability_append`, `suffixProduct_length_zero`, `probability_lower`, `probability_upper`, `lowerAt_sound`, `upperAt_sound`, `branchLower_sound`, `branchUpper_sound`, `lowerFilled_sound`, `upperFilled_sound`, `inactive_prefix_prunable`, `exact_leaf_probability` | Source-reviewed proof drafts |
| Lemma 2: MI information geometry | None | **Paper-proved, not yet formalized**. Standard log-sum/convexity proof and boundary continuity must be formalized separately |
| Theorem 3: vertex/grouped envelopes | `certified_prefix_upper`, `certified_prune` under a `BoundCertificate.sound` input | **Conditional formalization only**. The verified envelope assumption must be discharged for actual EPIK log-MI; the exact box maximum and group bound are paper-proved, not Lean-proved |
| Theorem 4: rank-exact best-first and DFS enumeration | `no_unseen_better`, `certified_prune` | **Conditional formalization only**. The heap implementation invariant and lexicographic tie argument are paper-proved and executable-checked, not fully Lean-refined |
| Theorem 5: exact comparison | None | **Paper-proved and independently tested**, not Lean-formalized |

The generic `BoundCertificate` is a data structure containing an information function, an envelope and a **proof obligation** that the envelope dominates every score in the box. It is not a new axiom or a proof that the supplied EPIK MI envelope is sound. This explicit boundary prevents the partial Lean development from being represented as a formal proof of the full paper. Mathematical research status is Claimed; formal verification status remains Partial.

Canonical and Solution files contain no admitted proof holes. Intentional `sorry` declarations appear **only** in the independent Palomar Challenge. The generated source correspondence check verifies exact statements, definitions and proof bodies textually; it cannot identify Lean elaboration errors or validate the mathlib API.
