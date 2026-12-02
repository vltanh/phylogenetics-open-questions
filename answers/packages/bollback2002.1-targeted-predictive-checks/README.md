# Feature-specific posterior predictive checks for model choice

**Question** `bollback2002.1` · **Outcome** Published resolution

Bollback's discussion of the ψη-globin pseudogene asks how to proceed when two models appear to fit equally well. He proposes checking a statistic sensitive to the particular model feature before dropping or adding parameters. Here “local” means a specified aspect of fit, such as the distribution of composition among taxa or the behavior of a single site class. Foster (2004) and Zhou et al. (2010) give direct instances of this procedure. [Bollback, p. 1179](https://doi.org/10.1093/oxfordjournals.molbev.a004175)

## Adding a composition vector

Foster compares homogeneous composition with a two-composition model on the same five-taxon bacterial 16S data. The Bayesian model samples substitution parameters, branch lengths and topology, and in the heterogeneous analysis it also samples the placement of the two compositions. Figure 5a–b gives posterior predictive tail areas of 0.26 and 0.37 for the unconstrained multinomial site-pattern statistic. Both therefore appear adequate by that statistic. [Foster, pp. 490–491 and Fig. 5a–b](https://doi.org/10.1080/10635150490445779)

Figure 5c–d repeats the comparison with the composition statistic \(X^2\). It sums \((O_{ib}-E_{ib})^2/E_{ib}\) over taxa \(i\) and bases \(b\), using pooled sample composition to compute \(E_{ib}\) for each realized or replicated alignment. The reference distribution comes from posterior predictive alignments on trees, so it accounts for shared ancestry. The observed value is 47.8 and lies beyond the range in the homogeneous figure. The two-vector model's tail area for this check is 0.35, giving a reason to retain the second vector. The paper separately defines a model-based \(X_m^2\) for the ML analysis using taxon expectations calculated under the fitted model. [Foster, pp. 487–488 and Fig. 5c–d](https://doi.org/10.1080/10635150490445779)

Foster uses the same idea to refine the Drosophila Xdh model by examining composition separately at each codon position. The third-position predictive tail area is 0.002 with two vectors and 0.077 with three. Four and five vectors give 0.137 and 0.256. These results support adding a third composition under the selected diagnostic. They also show how to examine whether extra vectors are still needed for that aspect of fit. [Foster, Figs. 7–8, pp. 492–493](https://doi.org/10.1080/10635150490445779)

## Retaining a rate component

Zhou et al. provide a second nested comparison. The CAT + CM mixture with and without discrete gamma rates passes both the among-site rate and within-site heterotachy discrepancy checks. Their additional statistic \(D^O\) measures disagreement between the fraction of time each site spends in the active state in stochastic maps and the expected fraction for that site under the model. On their five alignments, Table 9 gives tail areas below 0.01 for CAT + CM and between 0.30 and 0.64 for CAT + CM + Γ. This reveals a problem with dropping the rate component that the first two diagnostics leave unresolved. [Zhou et al., Eq. (13) and Tables 7–9](https://doi.org/10.1093/molbev/msp248)

These cases implement the original proposal with a specified feature, a discrepancy applied to observed and replicated data, and a comparison before and after adding a parameter component. Passing a finite collection of checks establishes compatibility with those summaries. If the intended feature has the same predictive distribution under both models, that feature cannot decide the model choice.

## Source check and credit

Foster's pinned p4 examples retain paired MCMC and checking scripts for the homogeneous and heterogeneous 16S models. Each `sFit.py` reads the same bundled alignment and computes both discrepancies. An independent calculation from the five 1,268-column sequences in that version gives \(X^2=47.8369140221\), which rounds to the published observed value. The paper mentions 1,287 sites after gap exclusion in its ML section. The pinned alignment comparison verifies the observed statistic to the reported precision. The posterior predictive tail areas above come from the published runs. [Pinned p4 scripts and data](https://github.com/pgfoster/p4-phylogenetics/tree/8e48e8f4a48c0d0c6f55e996ddd1947d1fddb8cb/share/Examples/K_thermus)

The open and closed PR search found no earlier package for `bollback2002.1`. PR #1055 discusses predictive checks in the separate context of candidate evolutionary models. The existing `huelsenbeck2002-testing.1` catalogue answer cites Zhou et al. for covarion fit. Bollback posed this question. Foster and Zhou, Brinkmann, Rodrigue, Lartillot and Philippe provided the published examples. The-Anh Vu-Le directed this catalogue review with assistance from OpenAI Codex. [PR #1055](https://github.com/vltanh/phylogenetics-open-questions/pull/1055)
