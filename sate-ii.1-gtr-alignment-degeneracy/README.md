# State splitting for equal-input alignment likelihood

**Question:** `sate-ii.1` (Liu et al., 2012). **Status: partial; unrestricted GTR remains open.**

For every alignment `A`, valid equal-input model tree `T`, and other topology `U` covering the same taxa, splitting each column by its observed states preserves every ungapped input row and gives

`likelihood(A, T) ≤ likelihood(trim(split(A)), zero(U)) = likelihood(split(A), zero(U))`.

The explicit `trim` operation removes every entirely gapped column and preserves both the input rows and the exact likelihood. The dominating target is therefore an alignment with no entirely gapped columns; using that convention also leaves every optimization upper-bound set unchanged.

This extends the published SATé-II Jukes–Cantor obstruction to the entire finite-state equal-input family, including F81 with unequal stationary frequencies. It permits arbitrary numbers of taxa, sequence lengths, finite alphabet sizes, and stationary distributions. The complete alignment optimization problems have identical sets of upper bounds on all topologies, even when frequencies are fitted within any common admissible family. A separate column bound allows arbitrary finite mixtures with common stationary frequencies.

The proof starts from the actual equal-input transition matrix and standard tree-pruning recursion. It proves their copy-or-reset expansion, then derives the bound; the representation is not assumed.

## Scope and remaining question

Gaps are missing observations and zero-length edges are allowed. The package does not claim a formal continuity argument for strictly positive lengths, a continuous rate-mixture result, a weighted-common-supersequence algorithm, improved inference accuracy, or a full GTR solution. The original K2P example already prevents extending this splitting argument verbatim to all reversible kernels with fixed frequencies. It does not settle GTR when all parameters and alignments may be optimized.

The remaining problem is to compare the complete alignment-and-parameter optimization under arbitrary GTR generators: either find another universal domination argument or prove a strict separation after optimizing over every alignment and parameter choice.

An unproved next direction is the four-sequence data `AC, AC, GT, GT`. A limiting equal-frequency K2P construction on the split grouping identical rows suggests score `1/64`, whereas the fully state-split uniform-frequency alignment has score `1/256`. This is an exploratory candidate only: no upper bound has been established over all alignments and all GTR parameters on another topology. Neither the candidate nor those calculations are part of the formal theorem package.

## Contents

- [Draft paper source](docs/paper.tex) and the generated `docs/paper.pdf`.
- `lean/F81Alignment/Defs.lean`: actual model, pruning, rows, and splitting.
- `Mixture.lean`, `Clusters.lean`, `Expansion.lean`: finite experiments, component bound, and exact equality with pruning.
- `Splitting.lean`: row preservation and universal domination.
- `Main.lean`: topology-independent bounds, fitted frequencies, and explicit-weight mixtures.
- `lean/palomar/F81Alignment/`: Challenge, Solution, comparator, and registry metadata.

| Paper | Lean |
|---|---|
| Theorem 1 | `universal_domination`, `trimmed_universal_domination`, `trim_preserves_rows`, `trim_preserves_likelihood` |
| Lemma 2 | `Requirement.marginal_le` |
| Lemma 3 | `expansion_conditional`, `expansion_marginal` |
| Lemma 4 | `site_split_bound`, `splitColumn_score` |
| Theorem 5 | `topology_bounds_iff`, `profiled_bounds_iff`, `bounds_iff_no_allgap` |
| Theorem 6 | `finite_weighted_mixture_bound` |

## Verification

**Current checkpoint: proof source drafted; compiler validation pending.** Local compilation was blocked by a saturated shared environment. Do not treat this checkpoint as a verified result until the independent build and axiom audit pass.

Lean and Mathlib are pinned to `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/F81Alignment/comparator.json
```

Only the Challenge contains intentional `sorry` statement placeholders. No proof source uses `sorry`, `admit`, `native_decide`, or a declared axiom. The Challenge copies `Defs.lean` exactly; the synchronization check detects drift. The Palomar project path is `sate-ii.1-gtr-alignment-degeneracy/lean`.

## Primary sources and credit

Liu et al. (2012), [SATé-II](https://doi.org/10.1093/sysbio/syr095), p.94 and Appendix1; Felsenstein (1981), [maximum-likelihood phylogenetics](https://doi.org/10.1007/BF01734359); Tuffley and Steel (1997), [likelihood and parsimony](https://doi.org/10.1007/BF02459419); Casanellas and Steel (2017), [equal-input models and random clusters](https://doi.org/10.1007/s00285-016-1055-8), Proposition5; Warnow (2012), [gaps and inconsistency](https://doi.org/10.1371/currents.RRN1308).

The search found no published statement of this precise F81 extension but does not conclusively establish priority. The random-cluster representation is existing work. The-Anh Vu-Le directed the project; OpenAI Codex (GPT-6 Astra Pro) wrote the draft proof, formalization, and manuscript. An independent research agent reviewed the mathematics and source-model fidelity; the explicit trimming extension addresses the issue it identified. No human mathematical review has been performed. Apache-2.0.
