# Unsubmitted research at the December 1 pause

The three questions requested at the start of this run have submissions. Sparse trinet reconstruction is Claimed, the logarithmic quartet approximation is Claimed, and the symmetry-node variance asymptotic is Literature. Their scopes, standalone revisions and remaining gaps appear in the [PR ledger](question-prs.tsv). [Sparse trinets, #599](https://github.com/vltanh/phylogenetics-open-questions/pull/599) · [Quartet approximation, #600](https://github.com/vltanh/phylogenetics-open-questions/pull/600) · [Symmetry-node variance, #601](https://github.com/vltanh/phylogenetics-open-questions/pull/601)

## Manuscripts saved locally

The worktrees are under `~/.local/state/agent-scratch/phylogenetic-theoretical-questions/`. Both commits below are local. The [outcome ledger](theoretical-outcomes.tsv) tracks submitted results separately.

| Question | Worktree and commit | Scope and checks at pause | Work remaining |
|---|---|---|---|
| `lindeberg2026.3` | `lca-encoding` at `3c83e21c88cec01c8f424d174080db9a0516218a` | Four-page manuscript on reconstructing full LCA-observation relations from a core and supported pairs. The Python check reproduced 1,023 star-core relations, nine supports for a core with multiple roots, and four expansions of a two-hybrid core. | Check the scope against the 2026 encoding preprint, finish the source bridge and Palomar package, and register the submission. Eight existing Lean theorem bodies have explicit placeholders. |
| `bauman2026-basis.5` | `basis-testing` at `3a32946f7108c52bbc7d1570f440fb03a14e0967` | Three-page manuscript on calibrating the Mahalanobis test on binary Yule trees. The Python check reproduced exact clade and daughter profiles through ten leaves and the marked daughter-row calculation through sixteen. | Review the moving-size hypotheses, finish the Lean theorem statements and Palomar package, and assess the separate relationship to the joint clade-distribution question `bauman2026-basis.3`. |

Both PDFs were readable at closeout. The Python checks passed again. Lean compilation remains deferred.

## Arguments preserved as notes

- **Frohn–Kelk tree-child parsimony** (`frohn2025-2approximation.4`, related .1 and .3). A proposed reduction uses one private 0-to-0 path per graph vertex and two reticulation leaves per edge. The intended switching optimum is twice the minimum vertex-cover size. The orchard extension uses hyperedge choices. Check path suppression and extraction, the orchard reduction sequence, and the precise assumptions of each inapproximability bound. The construction and proposed upper bound are in `treechild-parsimony/continuation.md` under the scratch directory.
- **Canonical LCA scaffold** (`lindeberg2026.7`). The notes propose an exact scoring rule for a fixed DAG, a family on which the canonical DAG retains a vanishing fraction of the optimum, and an exact decomposition at articulation taxa. The proof and algorithm still need a manuscript and checks. Nearby ideas on minimum representatives and the matroid question (.8 and .9) are also recorded in `lca-relations/queue.md`. The complexity of the unrestricted maximum-subset question (.6) has its own submission. [PR #713](https://github.com/vltanh/phylogenetics-open-questions/pull/713)
