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

## Formal coverage

The paper PDF builds. Palomar metadata, the metadata schema, static Lean source rules and exact sharing of the definitions between the library and Challenge all passed. The Lean source contains nine draft proof bodies. It treats minimum representatives, quartet bag coverage, the cardinality of union bags, the local table's equivalence to existence of compatible assignments on its full decomposition tree, elementary state counts and the separator width arithmetic. The topology-specific completeness, gluing and running-time proofs are manuscript arguments. No Lean build, kernel replay, external registry submission or external peer review has been completed.
