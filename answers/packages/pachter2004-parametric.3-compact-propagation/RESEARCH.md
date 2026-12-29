# Research record for `pachter2004-parametric.3`

## Exact scope

Theorem 4 gives fixed-dimension vertex-list propagation using convex hulls of unions and Minkowski sums. Section 3 notes that an HMM multiplies predecessor values by monomials, so its Minkowski sums are translations. Section 6, p. 16143 asks for better algorithms in high dimension and points to unequal costs for different geometric operations. Its cited algorithm takes inequality polytopes in general position and outputs facets. The draft works with rational hull and Minkowski-sum circuits, including the translated predecessor recurrences of layered path models. [Pachter–Sturmfels, Theorem 4, §3 and §6](https://pmc.ncbi.nlm.nih.gov/articles/PMC528961/)

## What was already known

- Fukuda, Liebling and Lütolf's reverse-search algorithm is output-polynomial for the facet list of a union hull under their general-position hypothesis and with inequality operands. Tiwary's Theorem 4 proves NP-completeness of inequality-representation inequality testing for two operands and an alleged union hull in variable dimension. The latter gives an obstruction to the same facet-output task without the general-position restriction. It does not address the original propagation theorem's vertex-only output from a compact expression. [Extended convex hull](https://doi.org/10.1016/S0925-7721(01)00032-3), [Tiwary, Theorem 4, p. 477](https://doi.org/10.1007/s00454-008-9097-3)
- When every input is already an explicit vertex list, pooling the points and checking each point in the convex hull of the others by linear programming solves the union-to-vertices task in time polynomial in that input length. Obtaining complete irredundant inequalities from vertices, or conversely vertices from inequalities, is a separate representation-conversion problem. The analogous unbounded-polyhedron hardness theorem does not imply bounded conversion hardness. [Fukuda, Polyhedral Computation FAQ, §§2.12 and 2.16](https://cddlib.github.io/polyhedral_faq/), [Khachiyan et al.](https://doi.org/10.1007/s00454-008-9050-5)
- Balas's disjunctive formulation uses scaled copies of the leaf inequalities. Martin, Rardin and Campbell express discrete dynamic programs by acyclic decision hyperflows. Kaibel and Loos' branched polyhedral systems use a similar arc formulation with disjoint descendant sets for simultaneously selected children, Condition (S.2). The draft gives the exact shared-circuit argument for hull and sum gates, where two occurrences of the same subcircuit contribute separately. Hrubeš and Yehudayoff §5.1 gives the tropical optimization recursion for monotone circuits. [Balas](https://doi.org/10.1016/S0166-218X(98)00136-X), [Martin–Rardin–Campbell](https://doi.org/10.1287/opre.38.1.127), [Kaibel–Loos, §§2–3](https://edocs.tib.eu/files/e01fn13/738040584l.pdf), [Hrubeš–Yehudayoff, §5.1](https://doi.org/10.4230/LIPIcs.CCC.2021.9)
- Huggins' iB4e uses an optimization oracle to extend an inner hull and confirm facets. Bussieck and Lübbecke's Algorithm 1 branches on endpoints when all coordinates are two-valued. The mixed-coordinate result combines endpoint faces with fixed-dimensional oracle hulls and keeps the total dimension unrestricted. [Huggins](https://doi.org/10.1007/11832225_24), [Bussieck–Lübbecke, Algorithm 1 and Theorems 2–3](https://or.rwth-aachen.de/files/research/publications/strongP01.pdf#page=4)
- Freund and Orlin prove containment hardness for explicit polyhedral formats. The new construction uses Simple Max Cut and keeps the original path operations, including constant width and unit arc labels. It supplies a certified list of extreme points and makes completeness of that list equivalent to the cut threshold decision. [Freund–Orlin](https://doi.org/10.1007/BF01582241), [Garey–Johnson–Stockmeyer, Theorem 1.2](https://doi.org/10.1016/0304-3975(76)90059-1)

The catalogue, existing packages, pinned label audit and GitHub pull requests across all states were checked for the stable ID and polytope propagation. PR #1242 treats progressive alignment, #591 treats three-parameter local alignment, and #850 gives a representation-size lower bound for a different alignment question. They do not give the same high-dimensional input/output statements. [Progressive alignment](https://github.com/vltanh/phylogenetics-open-questions/pull/1242), [Three-parameter local alignment](https://github.com/vltanh/phylogenetics-open-questions/pull/591), [Protein alignment output bound](https://github.com/vltanh/phylogenetics-open-questions/pull/850)

## Limits and checks

The compact system supports membership, linear objectives and implicit normal cones at known points. The mixed-coordinate algorithm outputs all root vertices for the stated class. The general hardness proof concerns terminal vertices of layered paths with position-dependent feature labels. Its hypotheses do not establish hardness in any fixed homogeneous biological HMM. The draft contains no empirical performance comparison with biological alignment software.

| Paper | Lean declaration in `CompactPropagation` |
| --- | --- |
| Theorem 1 | `gate_flow_exact` |
| §2, normal cone characterization | `normal_cone_from_gate_potentials` |
| Theorem 2, prefix feasibility | `prefix_support_test` |
| Theorem 2, endpoint faces and vertices | `endpoint_fiber_vertices` |
| Theorem 3, cut size identity | `cut_norm_identity` |
| Theorem 3, width and label construction | `layered_cut_realization` |
| Theorem 3, completeness reduction | `listed_vertices_complete_iff` |

The Lean draft uses set-valued leaves and gives the mathematical projection statement. The manuscript supplies linear encodings, bit bounds and complexity consequences. The Python verifier uses rational masses, exact oracle faces with up to two unrestricted coordinates, and direct unit-labelled path enumeration in small cut instances.
