# Quartet concordance at a trapped root and the topology of anomalous networks

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Lean statements](lean/palomar/RootBlob/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

[Ané, Fogg, Allman, Baños and Rhodes](https://doi.org/10.1007/s00285-024-02050-7) ask whether a root-trapping two-blob can make its displayed quartet anomalous. The matching probability $q$ for two lineages entering at $u$ and two at $v$ satisfies

$$
\frac13+\frac23 e^{-T}\,\mathbb E\!\left[\sum_e(e^{t_e}-1)(g_e-d_e)^2\right]
\le q\le 1-\frac23e^{-T}.
$$

Here $t_e$ is population length, $T$ is their sum, and $g_e,d_e$ are single-lineage occupation probabilities from the two entrances, conditional on the locus-specific inheritance vectors. The graph may have arbitrary level. Separate stems of total length $a+b$ give matching probability $1-e^{-(a+b)}(1-q)$. The equivalent tree edge has length $-\log(3(1-q)/2)$ in $[0,T]$ before adding these stems.

## Equality and anomalies

At the entrances $q=1/3$ exactly when the flows agree on every positive-length population almost surely. When every deterministic parent choice lies in the support, it suffices to compare the positive-length populations visited in every switching. This covers positive inheritance correlation with positive parental probabilities. Under independent inheritance the averaged flows can agree even when individual switchings disagree.

The entrance result gives the sign needed in Conjecture 6. For Conjecture 7 the manuscript applies the graph reduction of Ané et al. to show that a hard anomaly on a binary four-taxon network requires a displayed $3_2$-cycle. A missing topology has minimum probability in every cycle-free reduction. A displayed topology is strictly above that minimum exactly when it occurs with positive effective length in a reduction terminal.

## What Lean verifies

The [network calculation](lean/RootBlob/ProcessRaw.lean) uses all available pair rates on a population DAG. [Integration](lean/RootBlob/ProcessNetwork.lean) covers arbitrary measurable parental rows. The [cycle implication](lean/RootBlob/Peel.lean) assumes the explicit tree and hybrid reduction rules. Their application to semidirected graphs uses the source paper's replacement and lowest-hybrid arguments. The [proof map](docs/FORMALIZATION.md) distinguishes the population model from the graph and distribution-specific interpretations.

The [star formula](lean/RootBlob/ProcessStar.lean) and [funnel comparison](lean/RootBlob/ProcessFunnel.lean) give a closed form and a lower bound for disjoint funnels. The [finite-genealogy argument](lean/RootBlob/GenealogyModel.lean) gives a separate proof under mixed-pair consistency, with an exact sampling correction. The [Poisson calculation](lean/RootBlob/ClockCapacity.lean) proves event probabilities independent of admissible clock capacity and permits different capacities before and after pruning.

The-Anh Vu-Le directed the research. Codex assisted with mathematical analysis, manuscript preparation, formalization and verification. The result is a draft with automated review and local Lean verification.
