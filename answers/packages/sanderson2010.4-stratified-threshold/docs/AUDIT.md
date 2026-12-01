# Mathematical scope and Lean source bridge

Sanderson, McMahon and Steel, pp. 4–7, define all-tree decisiveness by exact induced restrictions of binary unrooted labelled trees. Their Theorem 2 gives bounds for a specified tree and allows an additional branch-resolution probability q. At q < 1 the recovery event in that theorem is stronger than coverage decisiveness. Page 10 explicitly asks about the simultaneous all-tree coverage event under random sampling. Steel and Sanderson's Theorem 2 identifies that event exactly by four-way partitions. The catalogue's earlier *The last covered triple determines phylogenetic decisiveness*, Theorem 1.1, already gives the homogeneous critical window and stopping theorem. Its heterogeneous design bound is one-sided. The companion on varying locus quality uses a common probability for all taxa at that locus, while the present probabilities vary by taxon class. The contraction companion concerns designated structures or full taxon sampling. These hypotheses and source links are in the [manuscript](paper.pdf).

| Paper result | Lean declarations in Strata | Interpretation |
|---|---|---|
| Lemma 2 | cut_necessity, cut_sufficiency | Good quantifies over every surjective four-colouring of the taxa. A crossing locus includes at least one member of each colour. Triples requires the three representatives to be distinct. |
| Equation (1) | finite_filter | success sums product-Bernoulli probabilities of all matrices satisfying Good. The filter sums over empirical types and all class triples and selects the best nonempty subprojection. |
| Theorem 1 | sharp_threshold | The number of taxa is exactly n. Each class size has the stated positive log-growth exponent. The cost optimizes over probability measures assigning zero weight to the all-ones word. The projected divergence sums full-pattern weights against the marginal log ratio, which groups to the usual marginal KL. |
| Homogeneous case | homogeneous | The single class has exponent one. |
| Corollary 3 | rare_strata | The class indices 0 and 1 denote the rare and common pools respectively. The expected count uses unordered rare pairs and one common taxon. |

All six theorem bodies in Results.lean have explicit `sorry` proofs; the six intentional Challenge placeholders restate their targets. The paper proves the empirical-type estimates, lower-side second moment and upper-side projection arguments. Lean encodes coverage through the published four-way theorem. No Lean build, axiom audit, Comparator or Palomar submission was executed.

The four-page PDF was built with Tectonic. The exact checker enumerated 98,304 matrices against every four-way partition on the tested sets, including repeated rows and empty rows. Using rational arithmetic it verified all 120 joint types of three rows in the two-taxon-overlap example. The single-class projection laws and the explicit rare-class exponents were checked numerically. Static Palomar metadata, source layout, copied definitions and six target signatures were checked. The v2 catalogue validator and index generator ran.

The-Anh Vu-Le is the responsible Formal Phylogenetics project maintainer. OpenAI Codex developed the stratified argument and the draft paper, executable checks and Lean statements. No human proof authorship or catalogue assessment is attested.
