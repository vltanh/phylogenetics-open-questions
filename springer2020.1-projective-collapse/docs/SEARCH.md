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
