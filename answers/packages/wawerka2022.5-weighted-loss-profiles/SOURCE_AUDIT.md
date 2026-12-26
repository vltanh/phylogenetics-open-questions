# Source and novelty audit

## Exact question

`wawerka2022.5`, *Embedding gene trees into phylogenetic networks by conflict resolution algorithms*, asks about extending conflict resolution to duplication and loss. It is distinct from the already attempted removed-vertex question `.2`, hardness question `.1`, and unrooted extension `.6`; those were excluded after checking remote branches and prior PRs.

The earlier conference entry `wawerka2021.5` specifically highlights duplication. The journal extension already includes an explicit duplication-only dynamic program and conflict resolution. That published part is credited as answered; it is not presented as our result.

## Primary sources checked

1. [Wawerka et al., WABI 2021](https://doi.org/10.4230/LIPIcs.WABI.2021.17), including the original definitions, direct/potential edge use, lower-bound/regularity results, and concluding questions.
2. [Wawerka et al., Algorithms for Molecular Biology 2022](https://doi.org/10.1186/s13015-022-00218-8), also [full text at PMC](https://pmc.ncbi.nlm.nih.gov/articles/PMC9119282/). Equation (1) is the signed edge-minus-one convention; gene labels may repeat. The section on duplication supplies its own recurrence. The discussion mentions a natural extension to duplication and loss but does not spell out the full weighted profile derivation given here.
3. [To and Scornavacca, BMC Genomics 2015](https://doi.org/10.1186/1471-2164-16-S10-S6). Exact duplication–loss switching inference with user-specified positive costs and level-dependent complexity is prior work. This rules out any claim that our solver is the first exact weighted network method.
4. [Libeskind-Hadas et al., Bioinformatics 2014](https://doi.org/10.1093/bioinformatics/btu289), *Pareto-optimal phylogenetic tree reconciliation*. Pareto profiles and event-cost sensitivity are prior work; our contribution is not the general profile concept.

Queries checked included exact author/title combinations with “duplication loss”, “weighted”, “optimal displayed tree”, “conflict resolution”, “optimal scenario”, and “smallest conflicting reticulation edges”. The search was performed on November 29, 2026. It did not reveal a published treatment of the precise tagged-certificate/profile extension developed here. This is a bounded search, not an exhaustive novelty certificate.

## Source fidelity

- The model is one globally selected displayed species tree, not independent lineage routing through the network.
- LCA embeddings permit repeated gene labels and absent host labels.
- Losses are counted below the image of the gene root. Extra losses on a prescribed root stem would be a different convention.
- `L = DC + 2D` uses the source's signed DC definition; it is not asserted for every convention called “deep coalescence”.
- Both conflicting branches are kept in exact search. The two displayed-tree sets need only cover the parent; they need not be disjoint.
- A profile gives minimum loss at each duplication count. At zero loss weight, some tied vectors can be omitted while an optimum representative remains.

## Formal boundary

All numbered manuscript results concern the explicit finite tagged-host syntax, recursive LCA embeddings, integer score identity, profile algebra, and work-count identities. They have matching Lean statements and proof drafts.

The graph-to-unfolding representation, origin-based memoization, Python operational complexity, exact conflict-recursion implementation, and illustrative all-height graph family are separately identified in manuscript Section 5. They are not hidden hypotheses of the formal statements and are not advertised as kernel-certified graph results. The package is **Partial** on the original question, with those refinements and actual Lean checking remaining.
