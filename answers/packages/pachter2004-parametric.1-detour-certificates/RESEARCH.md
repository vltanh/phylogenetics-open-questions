# Research record for `pachter2004-parametric.1`

## Exact question

Section 4, p. 16141 distinguishes optimization for a fixed observed pair from the map assigning an alignment to every pair of strings of fixed lengths using one common model. Equation (4) and Table 1 use all nine adjacent move transitions and one emission per move. Initial and terminal transition factors are absent. Match emissions depend on the ordered pair of letters, whereas insertions and deletions each emit one letter. The question refers to the vertices of the Newton polytope of the entire polynomial map. [Pachter–Sturmfels (2004), §4, Equation (4), Proposition 6 and Table 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC528961/)

Permanent ties arise when two paths have identical monomials. The vertex result therefore recognizes tuples of exponent vectors and describes the fixed representative or singleton-fiber condition for a path-valued map. The additional lexicographic theorem handles tied optima even between different vectors on normal-fan boundaries.

## Prior work

- Proposition 6 of the companion paper establishes the correspondence between inference functions and Newton-polytope vertices for the polynomial map. The proof uses the Minkowski sum of the observation polytopes. The parametric alignment article's Theorem 4 and Proposition 5 compute one observation's polytope and its normal fan. This draft uses those geometric correspondences and gives small certificates entirely in the integer move and emission counts for proposed maps. [Tropical geometry of statistical models, Proposition 6](https://pmc.ncbi.nlm.nih.gov/articles/PMC528960/), [Parametric inference for biological sequence analysis, Theorem 4 and Proposition 5](https://pmc.ncbi.nlm.nih.gov/articles/PMC528961/)
- The same authors restate the alignment-function characterization as open in §5, p. 16 of their 2007 review. They distinguish the 33 free DNA coordinates for the algebraic model from stochastic row-sum constraints in applications. This draft covers the Newton-polytope question, including independent coordinates in the open unit interval. Individual stochastic row sums add restrictions and are outside this result. [The Mathematics of Phylogenomics, §5, p. 16](https://www.its.caltech.edu/~matilde/PhylogeneticAlgGeom.pdf#page=14)
- Elizalde and Woods give a polynomial bound for a fixed number of parameters in their Few Inference Functions Theorem. Section 2.2 and Definition 8 explain fixed lexicographic tie-breaking, and §2.4 relates the counting problem to the Newton polytope. Elizalde's book chapter §9.3 treats sharp growth for a two-parameter alignment scoring family. The results count or bound inference functions. The new criterion decides whether one specified map is among them for the full independent-parameter Eq. (4) model. [Elizalde–Woods, Theorem 1 and Definition 8](https://www3.stat.sinica.edu.tw/statistica/oldpdf/A17n47.pdf), [Elizalde, Inference Functions](https://doi.org/10.1017/CBO9780511610684.013)
- The catalogue literature records for `gusfield1996.1` and `waterman1992.2` apply polytope propagation to single observations. The archived PR #228 is for `pachter2004-parametric.2`, a separate integration question. Repository searches, the pinned ledger and all-state PR queries for the stable ID and “parametric inference” yielded no earlier direct answer to this ID. [PR #228](https://github.com/vltanh/phylogenetics-open-questions/pull/228)

## Proof and checks

Theorem 1 uses the strict homogeneous theorem of alternatives after decomposing path differences into single excursions. It bounds certificate support using the projected feature dimension and bounds integer coefficients using determinants. Theorem 2 gives a two-distinct-summary Viterbi step and a polynomial-size extended linear system. Theorem 3 applies the mixed weak/strict alternative to marked detours and reaches the lexicographic selections on parameter boundaries.

The Python verifier covers every binary observation through lengths three in each word, samples proposed paths and weights reproducibly, and checks 6,185 detour decompositions, 1,575 separation and lexicographic queries, and 896 tied summaries. It also exhausts the alphabet sizes one and two at word lengths one and one, checking each inconsistent gap order by an explicit balanced pair and each consistent choice by a scoring vector.

| Manuscript | Lean declaration in `AlignmentDetours` |
| --- | --- |
| Section 1, information preserved by projection | `projection_preserves_summary_equality` |
| Theorem 1, general detour argument | `realizable_iff_no_balanced_detours` |
| Theorem 1, exact Eq. (4) HMM | `pair_hmm_detour_certificate` |
| Theorem 2, translation of two best distinct summaries | `two_best_survive_translation` |
| Theorem 2, explicit linear inequalities with potentials | `margin_iff_coordinate_potentials` |
| Theorem 3, lexicographic alignment maps | `lexicographic_detour_certificate` |

The Lean source uses edge-labelled graphs with stateful vertices. The manuscript supplies the convex-geometric equivalence with the source, conservation identities, and runtime analysis. Six proofs remain unfinished and compilation is deferred.
