# Paper-to-Lean correspondence

All source names below are in namespace `MdcKernel`; standalone files use `MdcKernelChallenge`.  The same definitions and signatures are copied literally into the independent Palomar files.

| Manuscript statement | Exact supplied source | Boundary |
|---|---|---|
| Literal lineage/clade model and Lemma 1 | `leaves_nonempty`, `clade_subset`, `clade_nonempty`, `lineages_zero_iff`, `lineages_pos`, `lineages_one_clade`, `missing_clade_cost`, `missing_clades_le_dc`, `dc_self`, `dc_zero_iff_clades` | `lineages` is the actual recursive maximal-subtree cut; the conventional LCA-embedding equivalence is explained in the paper and independently checked, not re-formalized as a graph theorem. |
| Theorem 2, `q ≤ score` | `clades_card`, `mem_common`, `consensus_cover`, `consensus_card_bound`, `deficit_le_total` | No Pareto hypothesis is needed. All input and candidate validity and common leaf sets are quantified. |
| Theorem 2, many-loci scan | `total_congr_clades`, `many_genes_input`, `input_scan_iff` | Equality is of clade families; ordered left/right presentations are not asserted equal. Duplicate loci remain separate summands. |
| Lemma 3, exact arity identity and budget | `Shape.count_identity`, `Shape.cluster_deficit_identity`, `consensus_shape_deficit`, `Shape.factor_taxa_bound`, `Shape.factor_count_bound`, `consensus_kernel_size` | `Shape` is a literal finite multifurcating inductive tree. `ConsensusShape` supplies its standard leaf and vertex-clade counts; the graph constructor is not formalized. The deficit identity is proved, not assumed. |
| Lemma 3, exact join scores | `lineages_node_left`, `lineages_node_right`, `dc_species_node`, `dc_graft`, `total_graft` | Matching side leaf sets and their disjointness are explicit. The nested consensus quotient construction is standard background and has independent literal tests. |
| Theorem 4, finite optimization and size implications | `consensus_kernel_size`, `kernel_size_bounds`, `product_optimum`, `product_optimal_iff`, `total_graft`, `input_scan_iff` | The formal optimization model is the product of literal local binary-resolution spaces. The published Lin–Burleigh–Eulenstein Pareto theorem and the nested cut/assembly bijections identify it with unrestricted complete MDC outside Lean. The global kernel theorem is therefore not claimed as an end-to-end kernel-checked graph algorithm. |
| Theorem 5, certificate correctness | `total_eq_treeWeight`, `treeWeight_node`, `Bellman`, `bellman_lower_bound`, `bellman_mdc_certificate` | Potentials are checked against all actual nonempty disjoint cluster splits. An attaining literal tree is globally optimal. |
| Published incomplete-input boundary | `triplet_dc_table` | The three literal rooted triplet scores are `(0,1,1)`. The induced-subtree convention is from Zhang; MINRTI W[2]-hardness is credited to Byrka–Guillemot–Jansson. The parameterized reduction and complexity classes are not formalized. |
| Theorem 5, number of split assignments | `split_assignment_count` | Exact `3^d` ternary assignment count. Imperative DP execution, running-time accounting and bit-complexity are paper/implementation statements. |

The sharp family is an explicit repeated three-taxon example, supported by the literal local costs, the exact join identity, product optimization, and exact checks through 24 factors. The paper does not claim a lower bound against every possible kernelization rule.

## Incomplete profiles

`restriction_spec` proves projection of clades and validity under nonempty restriction. `clade_laminar`, `mixed_budget` and `anchor_frontier` bound the mixed proper subclades of a smallest enclosing gene clade. `anchor_average` supplies a low-score witness, and `induced_join` charges exactly the joins surviving restriction. Enumeration and complexity are proved in the manuscript.

## Published consensus decomposition

The repository's Fischer reference uses an established equivalence to identify a combinatorial definition with its phylogenetic interpretation. Here the new finite claims use the local-resolution product model. Lin, Burleigh and Eulenstein (2012), Theorems 1–2, identify this model with unrestricted optimization for complete rooted binary profiles.

`product_optimum` and `product_optimal_iff` quantify the usual componentwise minimum hypotheses and prove the sum consequences. They do not assert that arbitrary input factors are already optimized. The actual local optimum certificate is `bellman_mdc_certificate`.

## Independent targets

Every supplied theorem, including helper lemmas, is an independent Challenge target. The Solution imports only Mathlib, contains the same model definitions, and includes the literal proof bodies. `sync_palomar.py --check` checks byte equality against the library sources. This synchronization is a source check, not elaboration or proof acceptance.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
