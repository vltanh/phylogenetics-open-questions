# Exact paper–Lean correspondence, and the formal boundary

**Mathematical paper status: Claimed. Formal status: Partial, source-reviewed, uncompiled.**

| Paper statement | Lean canonical declaration / Palomar wrapper | What is actually proved in Lean source |
| --- | --- | --- |
| Lemma 3.1: among 24 labeled 4-taxon simple galls, exactly one displays S4 | `GambetteCertificates.four_leaf_unique` / `GambetteSaturationSubmission.four_leaf_unique` | The exact 4-finite-index and 7-triplet-set table, using `by decide`; **not** the proof every candidate restriction is a simple gall |
| Lemma 3.2: one of 10 leaf-attachment triplet signatures satisfies 01|2 | `attachment_unique` | The exact **numeric signature table** and bit-zero selection; the graph-to-table interpretation and exhaustiveness of the ten positions are in paper and Python, not Lean |
| Theorem 2.1: the five selected triplets belong to N | `defining_subset_target` | The bitmask inclusion, not actual graph path reachability |
| Theorem 4.1: five genuine competitor network signatures are distinct from the target | `every_competitor_misses` | Numeric signature inclusion failure, not graph isomorphism |
| Theorem 4.1: five omitted triplet sets are pairwise disjoint | `omissions_disjoint` | Numeric pairwise-disjoint bitwise masks, not the universal hitting argument |
| Full theorem: N is L1-defined by S | **No Lean declaration** | Complete mathematical paper proof and exact graph enumerator only |
| Full minimum-size-five theorem | **No Lean declaration** | Combinatorial argument plus five explicit witnesses in paper and Python |
| Softwired cluster implication | **No Lean declaration** | Credited published result, paper deduction |
| Runtime/full enumeration completeness | **No Lean declaration** | Paper lemma and independent exhaustive generator |

Definitions are duplicated exactly in the independent Challenge and canonical library; the Solution imports the canonical source and matches the five wrappers. No `sorry`/custom `axiom` in canonical proof/Solution. Five `sorry` goals in independent Challenge are intentional.

**No Lean compilation, kernel checking, Comparator, NanoDa, runtime axiom audit, external Palomar submission, original-author or human expert endorsement** is claimed. The v0.4 metadata describes the partial formalization. The original mathematical result is a *claimed draft*, not a formally verified settlement.
