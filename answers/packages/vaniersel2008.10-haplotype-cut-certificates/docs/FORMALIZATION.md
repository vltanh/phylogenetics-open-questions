# Formalization map

Each numbered proof in the [paper](paper.pdf) has a label in the [statement table](theorem-map.tsv). The [reference table](paper_routes.tsv) records which numbered results its proof uses. The [route check](../checks/check_routes.py) compares these references to the Lean audit.

## Model

[Resolution definitions](../lean/HaplotypeCuts/Defs.lean) treat rows as ternary functions on sites and haplotypes as Boolean functions. The integer lower bound requires distinct nontrivial genotype rows. The [greedy constructor](../lean/HaplotypeCuts/GreedyDefs.lean) works on ordered indices. The [mixed constructor](../lean/HaplotypeCuts/MixedDefs.lean) extracts the haplotypes forced by trivial rows before matching. Its ratio holds for distinct inputs with a column bound of at least two.

[Endpoint demands](../lean/HaplotypeCuts/PhaseDefs.lean) distinguish the perfect pool from its paid endpoints. The [phase tests](../lean/HaplotypeCuts/ParityDefs.lean) use missing gametes and the disagreement identity on triples of sites. The [canonical graph](../lean/HaplotypeCuts/GraphDefs.lean) has one vertex per distinct canonical haplotype. The [table program](../lean/HaplotypeCuts/TableDefs.lean) materializes the charge for every subset of each scope. The [solver](../lean/HaplotypeCuts/SolveDefs.lean) accepts selectors from nonempty finite inputs. On column bound two, `mpph_optimal` verifies the returned perfect resolving family against every feasible budget. Rejection rules out all feasible budgets.

The four-gamete condition defines perfect phylogeny here. Runtime analysis, the characterization by explicit trees, the illustrative cycle formula and the test harnesses are outside Lean.

## Correspondence

| Paper label | Target | Proof module | Content |
| --- | --- | --- | --- |
| `lem:basis` | `smallCutSpan_eq_top` | [BasisExistence](../lean/HaplotypeCuts/BasisExistence.lean) | Small separating cuts span the vertex functions. |
| `lem:basis` | `cutCertificate_exists` | [BasisExistence](../lean/HaplotypeCuts/BasisExistence.lean) | Basis extraction leaves at most one fewer cut than vertices. |
| `lem:density` | `cut_basis_density` | [Counting](../lean/HaplotypeCuts/Counting.lean) | The edge incidence inequality retains each cut capacity. |
| `lem:density` | `certificate_density` | [Counting](../lean/HaplotypeCuts/Counting.lean) | Uniform capacities bound the number of edges. |
| `thm:main` | `coordinate_small_separation` | [Haplotypes](../lean/HaplotypeCuts/Haplotypes.lean) | Distinct haplotypes are separated by a bounded coordinate cut. |
| `thm:main` | `general_lbsha` | [Main](../lean/HaplotypeCuts/Main.lean) | The general lower bound holds for distinct nontrivial rows. |
| `cor:approx` | `used_resolution_approximation` | [Main](../lean/HaplotypeCuts/Main.lean) | Every used resolution satisfies the strict size comparison. |
| `ex:sharp` | `example_valid` | [Examples](../lean/HaplotypeCuts/Examples.lean) | The two triangles share one haplotype. |
| `ex:sharp` | `example_optimal` | [Examples](../lean/HaplotypeCuts/Examples.lean) | A resolving set for the triangle example needs at least five members. |
| `ex:sharp` | `square_valid` | [Examples](../lean/HaplotypeCuts/Examples.lean) | The square is a binary resolution. |
| `ex:sharp` | `square_incompatible` | [Examples](../lean/HaplotypeCuts/Examples.lean) | Opposing fixed alleles preclude a shared endpoint. |
| `ex:sharp` | `square_optimal` | [Examples](../lean/HaplotypeCuts/Examples.lean) | The square has optimum four for ordinary parsimony. |
| `lem:sharing` | `alleleCompatible_iff` | [Greedy](../lean/HaplotypeCuts/Greedy.lean) | The coordinate condition is equivalent to a shared endpoint. |
| `thm:matching` | `incompatible_rows_lower_bound` | [Matching](../lean/HaplotypeCuts/Matching.lean) | Endpoints of incompatible rows are disjoint. |
| `thm:matching` | `matching_resolution_approximation` | [Matching](../lean/HaplotypeCuts/Matching.lean) | A maximal matching certificate gives the strict factor. |
| `thm:greedy` | `greedy_correct` | [Greedy](../lean/HaplotypeCuts/Greedy.lean) | Greedy pairing resolves its input and bounds cardinalities. |
| `thm:greedy` | `greedy_resolution_approximation` | [Greedy](../lean/HaplotypeCuts/Greedy.lean) | The greedy output satisfies the strict comparison. |
| `thm:mixed` | `mixed_resolves` | [Mixed](../lean/HaplotypeCuts/Mixed.lean) | Fixed rows and residual matching resolve the whole matrix. |
| `thm:mixed` | `mixed_bound` | [Mixed](../lean/HaplotypeCuts/Mixed.lean) | Residual density yields an explicit additive saving. |
| `thm:mixed` | `mixed_approximation` | [Mixed](../lean/HaplotypeCuts/Mixed.lean) | The strict factor includes trivial rows. |
| `lem:demand` | `mpph_iff` | [Strip](../lean/HaplotypeCuts/Strip.lean) | Full demands are equivalent to the perfect phylogeny budget. |
| `lem:strip` | `strip_iff` | [Strip](../lean/HaplotypeCuts/Strip.lean) | Removing a pendant column transfers the exact budget. |
| `lem:strip` | `strip_progress` | [Strip](../lean/HaplotypeCuts/Strip.lean) | Each projection preserves the column bound and removes an active site. |
| `lem:phase` | `true_phase_passes` | [Parity](../lean/HaplotypeCuts/Parity.lean) | A perfect family satisfies the missing-pair and triangle tests. |
| `lem:phase` | `unique_phase` | [Parity](../lean/HaplotypeCuts/Parity.lean) | At most one disagreement bit passes on a feasible reduced input. |
| `thm:forced` | `forced_pair` | [Parity](../lean/HaplotypeCuts/Parity.lean) | Every perfect resolution uses the canonical unordered pair. |
| `thm:forced` | `support_covers` | [Parity](../lean/HaplotypeCuts/Parity.lean) | Canonical pairs always resolve the matrix. |
| `thm:forced` | `support_subset` | [Parity](../lean/HaplotypeCuts/Parity.lean) | Every perfect resolution contains the canonical support. |
| `lem:width` | `fringe_nonempty` | [Graph](../lean/HaplotypeCuts/Graph.lean) | A nonempty graph with small coordinate cuts has a low-degree vertex. |
| `lem:width` | `small_step` | [Graph](../lean/HaplotypeCuts/Graph.lean) | Elimination keeps the capacity bound and leaves at most two neighbors. |
| `lem:width` | `phaseGraph_narrow` | [Graph](../lean/HaplotypeCuts/Graph.lean) | Every coordinate cuts at most two canonical edges. |
| `lem:dp` | `tabulate_size` | [Tables](../lean/HaplotypeCuts/Tables.lean) | A scope of size at most two uses at most four table entries. |
| `lem:dp` | `contract_fits` | [Tables](../lean/HaplotypeCuts/Tables.lean) | Contracted scopes fit the filled graph. |
| `lem:dp` | `contract_total` | [Tables](../lean/HaplotypeCuts/Tables.lean) | Local elimination preserves the pointwise minimum. |
| `lem:dp` | `minimize_correct` | [Tables](../lean/HaplotypeCuts/Tables.lean) | Elimination and reconstruction return a minimizing subset. |
| `thm:residual` | `finish_exact` | [Residual](../lean/HaplotypeCuts/Residual.lean) | The residual solver rejects infeasible inputs or minimizes paid haplotypes. |
| `thm:exact` | `expand_valid` | [Solve](../lean/HaplotypeCuts/Solve.lean) | Expansion reconstructs a valid plan within the transferred budget. |
| `thm:exact` | `solve_exact` | [Solve](../lean/HaplotypeCuts/Solve.lean) | Recursion produces an exact weighted solution or certifies infeasibility. |
| `thm:exact` | `mpph_optimal` | [Solve](../lean/HaplotypeCuts/Solve.lean) | The returned perfect family is optimal over all resolutions. |
