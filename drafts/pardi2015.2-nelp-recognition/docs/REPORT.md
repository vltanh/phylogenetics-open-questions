# Verification and scope report

This package remains **Partial** for `pardi2015.2`. It proves an exact NELP
recognition characterization and counting recurrences, but it does not construct
the requested network-inference method selecting one representative from each
indistinguishability class. All eighteen original Lean targets are verified;
that does not fill the remaining theoretical inference-method gap. The original
PR remains open. The separate `pardi2015.1` conjecture is also not settled here.

## Literal source model

Pardi and Scornavacca's Definition 2 defines a weighted path using both a directed
route and a length choice on each traversed edge. Thus two different choices on
the same route can be different weighted paths. The reduction's use of a tree
with two lengths per spine edge is permitted by that definition. Its finite
positive length alternatives are not ordinary single-length metric trees.
The source's Discussion recommendation 3 asks for canonical inference methods;
recognizing a certificate alone does not answer it.
[Original paper, Definition 2 and Discussion](https://doi.org/10.1371/journal.pcbi.1004135).

The 2019 notice concerns a typesetting republication. Equal-Subset-Sum hardness
is prior literature, with the positive-input convention stated in the accessible
ESA 2019 primary paper. These citations are credited ingredients rather than a
verified published complete answer to the original inference direction.
[Correction](https://doi.org/10.1371/journal.pcbi.1007137) ·
[Equal-Subset-Sum primary source](https://doi.org/10.4230/LIPIcs.ESA.2019.73).

## Original statements and mathematical content

All original library theorem types and all eighteen independent Challenge and
Solution statements are preserved. The original Lean/Mathlib pins, Lake files
and original Comparator configuration are unchanged. The shared definition
blocks match exactly. [Fidelity record](../checks/signature-fidelity.json).

The repair replaces eight automatically generated finite-index bound proofs
with elementary `Nat` lemmas, identically in Defs and the independent Challenge.
The root vertex remains zero; the terminal remains the same leaf; adjacency,
parent, rank, weighted paths, length equations and counting recurrences are
unchanged. `scripts/OriginalDefinitions.lean` includes the four original
omega-based functions and proves all four repaired functions definitionally
equal to them with `rfl`. All four compatibility proofs are checked and use
only the standard axioms. No bound, data value or mathematical hypothesis changed.

Solution directly imports the public Defs interface and its full private proof
data. Lean 4.37 requires separate `public import Defs` and `import all Defs`
directives. This exposes proof bodies required by exact constant comparison.
Explicit finite bounds avoid module-specific private auxiliary names generated
by omega in the Challenge and library. Comparator checks every shared constant;
no helper or axiom was whitelisted to bypass the mismatch.

Earlier proof repairs expand the original adjacency/parent case splits,
make finite-value equalities explicit for arithmetic, update a list-cancellation
lemma name, rename a reserved local binder and disambiguate induction variables.
The original statements, argument cases and proof environments remain intact.
These are elaboration and proof-mechanics repairs, not changes to the research
claims. The only recorded route difference is that the range argument invokes the earlier injectivity characterization explicitly in Lean, whereas the manuscript uses it in words without repeating its theorem label. The counting argument is the same.

## Formal coverage and limits

| Source claim | Checked original declarations | Boundary |
| --- | --- | --- |
| Literal caterpillar and binary structure | Vertex count, children, rank, unique root and parent correspondence | All literal vertices and endpoint cases |
| Exact reduction | Terminal length, NELP/injective subset sums, subset collision and positive Equal-Subset-Sum equivalence | The graph interpretation uses strictly positive increments so each edge's two options are distinct |
| Necessary range bound | `nelp_total_increment_bound` | Finite cardinality argument on the same subset sums |
| Root-only recognition | `root_only_iff` | Explicit weighted arc lists and common-prefix cancellation |
| Saturated counting | Histogram recurrence, capped-count identity and collision criterion | Counts retain multiplicity; no set-of-lengths shortcut |
| Topological completeness and length bound | `pathWeights_complete`, `pathWeights_length_bound` | Fuel-unrolled recurrence, with the original topological-order hypotheses |

The finite equivalence is proved on the original endpoint-and-selection path
representation. The source's directed tree route is unique, and selecting a
spine edge means taking its second length. For positive increments this
represents exactly the source's weighted paths. The generic graph-library
path isomorphism and the complexity-class transfer from published NP-completeness
remain explicit manuscript arguments rather than Lean theorems.

Likewise, the pseudopolynomial topological implementation, operation counts and
predecessor-pointer witness extraction are reviewed Python reference code.
Naive evaluation of the Lean fuel-unrolled specification is not claimed to
have that table runtime. None of these boundaries is hidden in a new hypothesis
of an original target.

## Executed checks

The pinned complete build and all 18 original target axiom checks pass. The
whole import-all audit checks 279 library/Solution declarations, including
private and generated declarations, and permits only `propext`,
`Classical.choice` and `Quot.sound`. Con-ron accepts 5,821 declarations in verified
mode; NanoDa and Lean default also accept the original targets. Exact measured
receipts and actual logs are in `checks/kernel-verification.json` and
`checks/integration-evidence/`.

The independent original finite checker passes 1,365 caterpillars, 120 additional
rooted DAGs, 212,628 endpoint pairs and 540,516 subset pairs, including 1,336
positive collision witnesses. Witnesses are checked against literal edge lists.
These finite checks supplement the proofs. Source alignment, the official
metadata schema, registry source requirements, proof admissions, file/module
limits, document tables, PDF generation and the deterministic source archive
are checked separately from kernel execution.

## Literature and status

The source's canonical-network uniqueness theorem and the credited singleton-
competitor observation are prior work. The new restricted certificate result
uses established Equal-Subset-Sum hardness and classical dynamic programming.
A focused review refreshed on 2026-12-01 did not identify an independent published
resolution of the full inference direction or this exact restricted package.
This is a limited literature screen, not novelty certification. The theoretical
inference algorithm remains missing; unmeasured empirical performance is not
the reason for retaining Partial. No Literature/Solved promotion is made.
