# Selection and prior-work audit

Screen date: 29 November 2026. Repository base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Repository

The coordinating audit retrieved all 286 PRs (open and closed, pages of 100/100/86) and all 307 remote branches (100/100/100/7). The local scan covered 308 remote refs including HEAD. It inspected branch-root directories, all-ref commit messages, all PR titles/bodies, and exact question-ID content outside `questions.tsv` and `drafts.tsv` in every branch. No `springer2020.1` question directory, PR, or prior attempt was found. The full remaining-ID scan returned eight unique lines, none for this question.

Related work was distinguished rather than ignored:

- PR 8: quartet sampling, nonreversible log-det, and spectral score obstructions.
- PR 103: integrated multilocus likelihood consistency, not branch-censored quartet histories.
- `sanderson2010.4-decisive-locus-threshold/discordance-and-collapse`: independent retention on known-backbone triplets; no MSC genealogy-length decomposition.
- PRs 247/253 already stopped `schrempf2016.5` and `.6`; PRs 137/179 recorded an earlier stopped `ane2011.1` route. These questions were excluded in this batch.

Audit endpoints: `https://api.github.com/repos/vltanh/phylogenetics-open-questions/pulls?state=all&per_page=100&page=1` (through page 3), and the corresponding `/branches?per_page=100&page=1` (through page 4). A later repository snapshot could contain concurrent work; these are the precise checks completed before selection.

## Primary literature

1. Springer et al. (2020), [10.1093/jhered/esz076](https://doi.org/10.1093/jhered/esz076). The catalogue and publisher-indexed methods text locate the open branch-collapse consistency question in ASTRAL_BP. We do not reinterpret it as requiring only the already-solved retroelement case.
2. Molloy, Gatesy and Springer (2022), [10.1093/sysbio/syab086](https://doi.org/10.1093/sysbio/syab086). The neutral insertion/bipartition consistency result is existing work; the catalogue itself records it as partial closure. Our per-locus union observation differs from counting insertion-induced bipartitions.
3. Zhang and Mirarab (2022), [10.1093/molbev/msac215](https://doi.org/10.1093/molbev/msac215), [primary full-text archive](https://pmc.ncbi.nlm.nih.gov/articles/PMC9750496/). Indexed full text supplied the definitions and theoretical statements. Direct full-text opening encountered a browser check; the complete supplementary proof appendix was not retrieved. The paper already defines path support `1 − product(1 − s_e)`, terminal-length weighting, and consistency conditions under MSC+Error+Support. These are credited, not reclaimed. Our claim uses a separate explicit coalescent-history calculation for interior lengths.
4. Simmons and Gatesy (2021), [10.1016/j.ympev.2021.107092](https://doi.org/10.1016/j.ympev.2021.107092). Empirical comparisons and recommendations for branch collapse; not used as a proof of the oracle model here.
5. Mirarab et al. (2014), [10.1093/bioinformatics/btu462](https://doi.org/10.1093/bioinformatics/btu462), [primary archive](https://pmc.ncbi.nlm.nih.gov/articles/PMC4147915/). Standard quartet-objective consistency and lack of anomalous four-taxon unrooted gene trees are background.

Search queries included: `Springer 2020 ASTRAL retroelement collapsed gene trees consistency anomaly zone`; `weighted ASTRAL internal branch length consistency quartet coalescent branch collapse`; `ASTRAL Poisson collapse`; `quartet branch censoring coalescent`; `gene trees collapsing exponential consistent`; and the weighted-ASTRAL paper title plus `Proof`, `Theorem 2`, and `Appendix`.

No retrieved primary source stated the full joint internal-length measure dominance theorem or the per-locus exponential-collapse consequence in this form. This is a bounded search, not a guarantee of novelty. The authors of the cited papers have not reviewed the draft.

## Follow-up: full-tree hard thresholds (30 November 2026)

Before strengthening the same question/PR, re-searched all-ref commit messages for `collapse`, `censor`, and `Springer`. The new `helmkamp2012.3-mutation-collapse-design` commit `dde3af26` concerns pairwise zero-mismatch distance collapse and allocation, not gene-edge contraction. The Springer commits are this package's existing work. No additional repository full-edge threshold consistency proof was found.

New primary-source queries included `ASTRAL consistency collapsing gene tree branches threshold internal branch length multispecies coalescent`, `ASTRAL statistical consistency support threshold collapse counterexample gene trees`, `multispecies coalescent quartet internal branch lengths collapse exchangeability arbitrary taxa consistency`, and exact variants of `gene tree collapse length threshold consistency`.

Rechecked the indexed full-text statements of Zhang--Mirarab (2022), especially its MSC+Error+Support assumptions and Limits and Future Work. Its support model permits an adversarial estimation bias subject to specified bounds; it explicitly warns that empirical support estimators need not satisfy its assumptions. Its branch-length weighting uses terminal quartet lengths. We found no statement of arbitrary-n joint full-internal-path multiset dominance or consistency of every fixed finite full-edge length threshold. The wASTRAL supplementary appendix remains unretrieved.

Further primary sources checked:

- Simmons--Gatesy (2021), above: documents both very short inferred-edge thresholds and bootstrap/aLRT collapsing, with empirical rather than a general MSC consistency analysis.
- Allman, Degnan and Rhodes, *Determining species tree topologies from clade probabilities under the coalescent*, [publisher record](https://www.sciencedirect.com/science/article/abs/pii/S0022519311003924): same-population lineage exchangeability is established background, not a novelty claim here.
- *Identifiability of Level-1 Species Networks from Gene Tree Quartets*, [10.1007/s11538-024-01339-4](https://doi.org/10.1007/s11538-024-01339-4): records the standard exchangeability argument for three/four focal lineages reaching a common population without an earlier focal coalescence. Our extension tracks the individual full-tree internal-path edge lengths, including auxiliary subdivisions and full-root suppression.

The strengthened contribution remains bounded by the true-genealogy observation model. Neither a finite-sequence bootstrap/aLRT theorem nor a new general exchangeability theorem is claimed.

The final coupling proof permits finite positive pairwise coalescent rates and additive metric rates fixed separately for each species population, provided all lineages occupying the same population share those rates. This uses the established same-population exchangeability principle above; the original homogeneous four-taxon formulas are not asserted under heterogeneous rates. Inherited lineage-specific rate multipliers remain excluded.
