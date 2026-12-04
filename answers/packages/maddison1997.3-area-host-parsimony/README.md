# Process-based parsimony for area and host trees

## Maddison’s question

Maddison asks how to score an area cladogram containing organism phylogenies, or a host tree containing associate phylogenies. Dispersal or host switching, coexistence, and hidden speciation or loss can explain some of the same patterns. The passage suggests treating noncompeting lineages in the same area or host like gene duplicates, and considers a lineage-sorting analogy for competing lineages. [Maddison (1997), “Which Process(es) to Invoke?”, p. 531](https://best.phylolab.net/papers/1997Maddison.pdf#page=10).

## Area cladograms

The TreeFitter analysis of Sanmartín and Ronquist takes organism phylogenies and their terminal ranges. For a candidate area cladogram it scores a reconciliation by adding costs for vicariance, duplication (speciation within one geographic unit), dispersal associated with speciation and local extinction. Within-area speciation counts a split at the scale of the chosen areas. This event can also reflect geographic separation within an area at a finer scale. The minimum score for one or more organism trees is the criterion for comparing candidate area cladograms. The implementation searches these cladograms heuristically. The authors use a lower-bound reconciliation algorithm that can give too low a score when it admits incompatible dispersals. [Sanmartín and Ronquist (2004), “Parsimony-Based Tree Fitting,” Fig. 5 and “Analyses,” pp. 226–229](https://doi.org/10.1080/10635150490423430).

Their Figure 5c varies duplication and dispersal costs while holding vicariance and extinction costs fixed. It compares the observed minimum cost with costs after permuting terminal associations. This gives a concrete way to compare the strength of the biogeographic signal across cost regimes in a data set. Their treatment of widespread terminals also allows alternatives based on recent dispersal or persistence across a geographic split. [Sanmartín and Ronquist (2004), Fig. 5c and “Widespread Terminals,” pp. 227–229](https://doi.org/10.1080/10635150490423430).

With a supplied organism phylogeny and terminal ranges, DIVA reconstructs ancestral ranges using a three-way cost for an ancestor and its two descendants. Within-area splits and disjoint division of a widespread ancestor’s range have zero basic cost. Area gains and losses incur costs. This implements a range-based criterion in the absence of an area cladogram. Ronquist then placed this scheme and event-based coevolutionary criteria, including maximum cospeciation, in a common cost-matrix framework. [Ronquist (1997), Figs. 1–2 and pp. 196–198](https://doi.org/10.1093/sysbio/46.1.195), [Ronquist (1998), p. 167](https://doi.org/10.1111/j.1096-0031.1998.tb00330.x).

## Host trees

Jane minimizes an analogous total event cost on a supplied host tree, parasite tree and terminal associations. Codivergence pairs a parasite split with a host split. Duplication permits two descendant parasite lineages to share one host. A duplication with host switching sends one of the descendants to another host lineage. A loss accounts for an absent parasite lineage on a host branch. For the original four-event objective, the dynamic program gives an optimum at a fixed relative ordering of host events, and the search over timings is heuristic. Jane 4 separately costs failure to diverge, in which one parasite species persists in both descendants of a host split. Its implementation traces that persistence for parasite species represented at tips. [Conow et al. (2010), Figs. 1–2 and “Implementation”](https://doi.org/10.1186/1748-7188-5-16), [Jane 4 event definitions](https://www.cs.hmc.edu/~hadas/jane/CostEvents.html).

These methods realize the requested choice by defining which processes are admissible and how they contribute to the fit. Competition-driven sorting of coexisting lineages is a separate biological explanation for departures from the inferred histories. An inferred loss records an absence under the model.

Maddison posed the question. The cited authors and software developers established the results. Codex checked the source match and prepared this record.
