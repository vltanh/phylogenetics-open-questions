# Exact correspondence and limits

| Paper claim | Lean target | Formal status |
| --- | --- | --- |
| Bad-triple deletion is equivalent to a hitting set | `valid_remainder_iff_hits` | Built and locally axiom-audited |
| Equivalent forbidden-subset certificate | `hits_iff_no_forbidden_subset` | Built and locally axiom-audited |
| Disjoint bad triples lower-bound deletions | `disjoint_packing_lower_bound` | Built and locally axiom-audited |
| Every network has a positive binary support tree | None | Paper proof ONLY |
| Strict triple metric gives a positive binary tree | None | Paper proof ONLY |
| Complete network singleton realization equivalence | None | Paper proof ONLY |
| FPT branching and time bound | Python + paper | Not Lean-certified |
| Complete three-approximation | Python + paper | Only packing lemma in Lean |

The independent Palomar Challenge copies the definitions and exact target signatures. The Solution imports the proof library. The pinned Lean build and local axiom audit passed. Comparator and NanoDa validation are pending.
