# Verification and paper–Lean alignment

## Completed

- The source-tree clades, sister groups, twelve ternary columns and common outgroup convention were checked against the primary method description.
- Every rooted topology on the six taxa was independently enumerated by set partitions of child sets and by retained binary joins: exactly 2,752 hierarchy families, including 945 binary topologies.
- Literal internal-coloring minima and a separate raw-tree two-state Sankoff recurrence agree for all 33,024 topology/column combinations.
- The winner has cost vector `(6,5,6)` and total 17; all other topologies score at least 18, with 18 attained.
- All 16,694 disjoint family joins preserve the finite cover. Lean reproduces cover completeness by a structural induction using checked closure and base facts.
- Every cost difference has an exact rational conic certificate, checked after multiplying out denominators. There are 54 distinct cost vectors. Every nonwinner has positive coefficient sum on the four facet rays plus the first coordinate ray; this proves uniqueness even when the third input weight is zero.
- The exact necessary/ sufficient inequalities were also compared against all candidate topologies for 1,331 weight triples in `{0,…,10}³`.
- Manuscript and Lean source were reviewed for mathematical agreement by the research agent and the coordinating agent; the final coordinate-boundary extension uses the same reviewed conic argument plus an explicit fifth rival.
- The five-page PDF was rendered and every page visually inspected. Metadata validates against the cached official v0.4 schema. Generated Challenge/Solution interfaces and package checksums are reproducible.

## Not performed

Lean compilation, kernel checking, axiom audit execution, Nanoda and the Palomar comparator have **not** run. This is an uncompiled source-reviewed proof draft. The finite reductions may be expensive to elaborate/check. Source checks cannot rule out Lean elaboration mistakes; no compilation success is asserted.

## Exact mathematical boundary

Candidates are arbitrary values of the explicit finite-label retained-fork `Tree` type satisfying disjoint-child validity and full leaf mask. Its retained clusters are the actual vertices used by the coloring objective. Binary refinements with contracted edges present conventional multifurcating rooted topologies. That representation is explained in the paper; equivalence to a separate external graph/tree library is not additionally formalized.

No score table, completeness claim, graph-coloring oracle, optimization oracle, or conic solver is assumed as an axiom. Python generates the finite data, but Lean proof terms independently demand every relevant equality and inequality via `decide +kernel`. There is no `native_decide`, `axiom`, `sorry` or `admit` in library or Solution code.

The finite minimum uses the all-zero feasible coloring as its seed. `parsimony_is_minimum` proves attainment and comparison with all internal colorings. Missing leaves can copy their parent's state; the explicit root term is the edge to the all-zero common outgroup.

## Alignment

| Paper | Lean declaration | Proof method |
|---|---|---|
| §3 character minimum | `parsimony_is_minimum` | Finite minimum induction, attained feasible coloring |
| Theorem 1 unique optimum | `exact_optimizer` | Structural finite cover and 17-versus-18 certificate |
| Theorem 1 strict gap | `strict_gap` | Same certificate |
| Theorem 1 strict consensus | `strict_consensus_exact` | Unique hierarchy plus explicit candidate witness |
| Corollary 2 five failures | `five_failures` | Explicit component, triplet and nesting witnesses |
| Corollary 2 incompatibility | `unanimous_relations_incompatible` | Universal finite-family incompatibility check |
| Theorem 3 optimum cone | `exact_weight_cone` | Four competitor necessities, exact rational conic sufficiency |
| Theorem 3 uniqueness on nonnegative orthant | `exact_unique_weight_cone_nonnegative` | Strict conic support; fifth rival forces `a>0` |
| Theorem 3 positive-weight specialization | `exact_unique_weight_cone` | Same theorem with positive coordinates |
| Corollary 4 | `central_weight_interval` | Substitute `a=c=1` and linear arithmetic |

`sync_palomar.py` copies definitions and target signatures directly from canonical library sources. The Challenge imports only Mathlib and contains ten intentional target holes. The Solution imports only Mathlib and contains the complete independent proof, including all finite data, under the same challenge namespace. It does not import the Challenge or its placeholders.
