# Source review and verification record

Date: 29 November 2026 (America/Chicago).

## Status and method

This is an **uncompiled Lean proof draft**. No Lean elaboration, compilation,
kernel run, axiom dependency audit, Comparator or NanoDa run has been performed.
The deliberate Challenge holes are not proofs. Source review, exact independent
computation and a rendered-paper inspection are the checks performed here.

The proof source was checked against Mathlib `v4.37.0-rc1`, commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The local source checkout was used to
inspect theorem names and argument forms, not to run Lean.

## Mathematical review

The research agent checked the finite support cover, integer row budget,
conditional character count, two-anchor degree gap, unknown-size classifier,
and union bound. A separate parallel research agent reviewed the manuscript and
main Lean dependency route read-only. That review found no mathematical blocker
in the degree classifier or constants and confirmed that the final probability
theorem derives a failure bound for the actual recovered family.

The independent review identified two Lean composition sites where cardinality
denominators needed normalization before equality/inequality transitivity. Both
were changed to explicit `hexact'` statements before composition. It also led to
explicit deterministic array-initialization cost and a clearer description of
the high-probability event. The finite-law weights were broadened from rationals
to reals so the formal probability model includes all finite pairwise-independent
uniform-column laws, not only rational ones.

## Main source bridges inspected

| Mathematical step | Source route |
| --- | --- |
| Every small support extends to a fixed-size superset | `Finset.exists_subsuperset_card_eq` |
| Allowed-word count | `Fintype.piFinset`, `Fintype.card_piFinset` |
| Occupancy cover upper bound | `Finset.card_biUnion_le`, `Finset.card_powersetCard` |
| Exact support partition | `Finset.card_eq_sum_card_fiberwise` |
| Row sums and fiber products | `Finset.sum_card_fiberwise_eq_card_filter`, `Finset.prod_fiberwise'` |
| Natural exponent budget | `Finset.sum_tsub_distrib`, `Finset.prod_pow_eq_pow_sum`, natural power monotonicity |
| Incidence-board edges | Explicit injective `cellEdge` map and `Sym2.eq_iff` |
| Acyclic edge bound | `SimpleGraph.IsAcyclic.ncard_edgeSet_add_one_le_card` |
| Unknown-size degree rule | Literal finite `rankSet` and `height`, `Finset.le_sup`, `Finset.sup_le` |
| Probability law | Finite sums of real weights, with nonnegativity and total mass one |
| Uniform event law | Explicit summation over equality fibers, not a supplied event bound |
| Number of noise pairs | `Finset.card_product_filter_lt` |
| Final failure probability | Literal bad-event cover and pointwise implication from failure to badness |

`PairCompatible` uses the published two-character acyclic-intersection-graph
representation. The prior tree-convexity equivalence is not re-proved here. The
new `compatible_sparse` bridge is proved from the explicit incidence graph and
edge count. The main recovery theorem only needs signal pair sparsity. The
feasible-family transfer assumes exactly that the signal is feasible and all
feasible families pass this necessary test; it does not assume maximality,
uniqueness or algorithmic success.

## Automated non-compilation checks

The synchronizer copies definitions and theorem signatures into the independent
Challenge and flattens the complete proof source into the independent Solution.
Its `--check` mode confirms byte-for-byte synchronization and exactly 16 intended
Challenge placeholders. It rejects `sorry`, `admit`, extra `axiom` declarations
and `native_decide` in definitions, library proof sources and Solution.

The independent Python checker uses integer arithmetic and exact fractions. It
checks 26,219 words, 66,064 cell boards, 31 anchor size vectors and 34,730
separated graphs. It separately enumerates candidate cliques on the smaller
graphs and verifies that the executable never marks joint multistate compatibility
as checked merely because it found a graph clique. Results are recorded in
`checks/results.json`.

The six-page PDF was rebuilt with LaTeX and rendered page by page with Poppler.
All six pages were visually inspected; no clipping, overlaps, missing symbols or
unresolved references were observed. The final LaTeX log has no overfull boxes.
The paper/Lean table and references are included in the rendered review.

## Remaining verification work

A later Lean build may expose elaboration or API-adjustment issues despite
source review. It must be followed by the axiom audit and Comparator/NanoDa runs
before making a kernel-verification claim. Python operation counts and the
interpreter's behavior are not formalized. The manuscript's Stirling notation,
elementary asymptotic reading and standard implementation costs are explanatory
consequences rather than extra independent Palomar targets.
