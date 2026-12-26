# Lean claim map

| Manuscript scope | Lean declarations |
| --- | --- |
| Finite size at fixed ordinary leaf and hybrid counts | `degree_balance`, `exact_vertex_count`, and `vertex_bound` count actual directed arc copies in the `Core` model. |
| Bivariate and reduced side symmetries | `moving_side_empty` proves that an invariant decoration with disjoint label sets can have labels only on fixed sides. `leaf_labels_on_side_cycle` gives the coefficient substitution for a nontrivial cycle. `fixed_count_average` gives the finite-group mean used in the orbit sum. |
| Correction at strict rank two | `two_sink_core_swap` checks the directed tree-side symmetry fixing both sinks. `fixed_sink_count` and `two_sink_head_coefficient` compute the full and identity-only contributions for the product of the tree and sink permutation groups. |
| Hybrid bound for the simple two-exit class | `reduced_head_rank_bound` proves the hybrid bound on abstract head trees with at least two children per internal head. |
| Explicit strict rank-three numerator | `rank_three_cleared_numerator` verifies the polynomial identity over the displayed weighted signature table. The executable checks compare that table with the enumerated generator and side actions. |

The declarations are in `GeneratorEnumeration`. The manuscript proves the canonical graph decomposition and graph-orbit correspondence, the resulting series, Lagrange extraction and analytic asymptotic. Its level-one chain demonstrates divergence at fixed leaf size in the unrestricted multigraph model. The catalogue enumeration, exact coefficient tables and approximations also have executable checks. [Manuscript](docs/paper.pdf) · [Independent checker](checks/independent.py) · [Comparator](lean/palomar/GeneratorEnumeration/comparator.json)
