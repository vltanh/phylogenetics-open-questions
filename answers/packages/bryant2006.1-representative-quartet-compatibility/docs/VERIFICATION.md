# Verification record

## Literature and repository search

The original 2006 paper used a display-graph treewidth bound and monadic second-order logic. Theorems 1 and 2 of Baste et al. give explicit dynamic programs for compatibility and strict compatibility in 2017. The general question about an explicit FPT bound is answered in the literature. The paper also identifies earlier definitive linked quartets and representative-taxon methods, treewidth approximation and the patchwork framework for finite-state constraint algorithms. Searches for improved bounded-degree unrooted compatibility, quartet primal graph width, branch decomposition and all-state repository PRs did not locate the degree-sensitive bound here.

[Original article](https://doi.org/10.1016/j.tcs.2005.10.033) · [Published general solution](https://doi.org/10.1007/s11538-017-0260-y) · [Linked systems](https://doi.org/10.2140/involve.2016.9.171) · [Representative quartets](https://doi.org/10.1109/TCBB.2016.2638911) · [Patchwork property](https://doi.org/10.1016/j.artint.2023.103880)

## Executable tests

The checks compared every partially resolved input on four through six labelled taxa to every corresponding binary output. They independently extracted the splits of each input from its adjacency tree and tested whether its representative constraints accept exactly its refinements.

| Labels | Distinct partially resolved trees tested | Binary outputs per tree |
|---|---:|---:|
| 4 | 4 | 3 |
| 5 | 26 | 15 |
| 6 | 236 | 105 |

Independent exhaustive checks of full supertrees on seven taxa agreed on 180 profiles, with 125 compatible and 55 incompatible. Every third profile was also solved with witness reconstruction enabled, and accepted witnesses were independently checked by their displayed splits. The certified-width fallback was tested on three paths and a clique on eight vertices. Independent review checked the encoding at multifurcations, width transfer, compatible bag amalgamation and balanced separators.

## Executed formal verification

Root batch 3687 passes the full pinned build and all **9 original targets**. The exhaustive import-all audit checks **89 public/private/generated declarations**. Actual con-ron verifies **3998 declarations**; NanoDa and Lean also accept. Only `propext`, `Classical.choice` and `Quot.sound` occur. All original Lean files, models, theorem types, proof bodies, pins and Comparator targets are byte-identical.

Lean verifies directional minimum witnesses, bag coverage and union cardinality, width arithmetic, the actual Boolean bag-assignment recurrence, finite state counts and separator inequalities. Binary representative completeness, unresolved-vertex refinement, phylogenetic amalgamation, display/primal decomposition implementation and full running-time proofs remain manuscript arguments.

Historical explicit-FPT question Solved/Literature; own degree-sensitive representative-quartet algorithm remains Claimed. [Measured receipt](../checks/root-verification.json) · [Source and proof-route report](AUDIT.md).
