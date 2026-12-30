# When does a sparse clade hybrid outperform greedy consensus?

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source conventions](docs/source-audit.md) · [Proof guide](docs/FORMALIZATION.md) · [Local checks](SUBMISSION.md)

**allman2011-clades.5 · Claimed · AI reviewed and Lean verified**

The [hybrid estimator](checks/infer.py) accepts high-frequency anchors and tests clade invariants by grouping observed clades according to their intersection with each candidate's complement. It uses at most $K^2 n$ coordinate additions on $K$ observed clades and $n$ taxa. The output is a rooted hierarchy, possibly unresolved.

## Accuracy on typical samples

The comparison measures exact recovery of a rooted binary species tree under the multispecies coalescent. Assume positive internal lengths, one lineage per species and independent, correctly observed gene trees. The hybrid is consistent at every such tree. Consistency is uniform for fixed taxa and a common positive lower bound on internal lengths. For $n\ge4$, the hybrid has **strictly higher average accuracy for all sufficiently large finite sample sizes** under every full-support distribution over binary topologies and positive internal lengths. This includes distributions with atoms. The required sample size may depend on the distribution.

Let $\gamma$ be the probability that some false clade is more frequent than every conflicting true clade. The probability that only the hybrid succeeds has lower limit at least $\gamma$, while the probability that only greedy succeeds tends to zero. For $n\ge4$ a robust quartet gives $\gamma>0$ under full support. For any law with $\gamma>0$, the hybrid's share of wins when exactly one method succeeds tends to one.

No estimator can beat greedy on a strict majority of all samples uniformly over these laws. For $\gamma>1/2$ a majority holds eventually. Under almost sure regularity, which holds for absolutely continuous lengths within each topology, the win probability and the greedy error both tend to $\gamma$. For these laws $\gamma<1/2$ makes a majority impossible eventually for any estimator. At equality the limit leaves the finite-sample sign open.

[Lean](lean/SparseClades.lean) proves the sparse identities, aggregation to ordinary STAR distances, separation from strict STAR fit, a uniform accuracy bound, the greedy decision criterion and the mixture comparisons. The paper derives the hypotheses from published MSC results, coalescent rates and exchangeability, and an embedded quartet coupling. The null-set argument establishes the exact greedy limit for absolutely continuous lengths. Sequence-derived gene-tree errors require separate assumptions.

## Run the estimator

Use Python 3.11 or later. A frequency table requires a nonnegative rational tolerance.

```sh
python3 -B checks/infer.py checks/example.json --tolerance 1/100
python3 -B checks/verify.py
```

Alternatively supply a JSON list of rooted binary gene trees on the declared labels.

```json
{"taxa": ["a", "b", "c"], "trees": [[["a", "b"], "c"], [["a", "c"], "b"]]}
```

For $m$ trees, omitting `--tolerance` selects $1/\lfloor\sqrt{\lfloor\sqrt m\rfloor}\rfloor$. This conservative consistency schedule can leave small samples unresolved. The same tolerance controls invariant acceptance and the anchor threshold $1/3+\tau$. The output includes the retained clades, conflicts, diagnostic scores and a Newick tree.

The [theorem map](docs/theorem-map.tsv) connects the manuscript to [Challenge](lean/palomar/SparseClades/Challenge.lean), [Solution](lean/palomar/SparseClades/Solution.lean) and [Comparator](lean/palomar/SparseClades/comparator.json).
