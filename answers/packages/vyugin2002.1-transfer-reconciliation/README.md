# Transfer-aware reconciliation with uncertain gene trees

**Question:** [vyugin2002.1](../../../questions/vyugin2002.1.json)

**Outcome:** Published resolution

V’yugin, Gelfand and Lyubetsky propose a species tree that minimizes total reconciliation cost across estimated gene trees. Their 2002 method maps each gene clade to its smallest containing species clade. It uses confidence in incoming gene edges to weight the cost of one-sided duplications and skipped species nodes. This lets poorly supported parts of an estimated gene tree contribute less. The introduction leaves lateral transfer to follow-up work. [V’yugin, Gelfand and Lyubetsky (2002), pp. 650–653 and Eq. (1)](https://doi.org/10.1023/A:1020667228952)

## The authors’ subsequent work

In 2003, the same three authors kept the weighted duplication/loss discrepancy $F$. To flag candidate transfers, they examined whether removing a gene and recomputing the mapping substantially lowered $F$, and whether the gene’s neighborhood mapped to distant parts of the species tree. The method diagnoses mismatches on supplied trees, with the proposed transfer inferred from the reduction or the neighborhood. The 2003 *In Silico Biology* companion sets out the relative change $(F_g-F)/F$ and the two ranking criteria. The underlying optimization still counts duplication/loss discrepancies. [V’yugin, Gelfand and Lyubetsky (2003), pp. 573 and 578–580](https://doi.org/10.1023/A:1025191411933) · [Lyubetsky and V’yugin (2003), pp. 20–22](https://doi.org/10.3233/ISB-00074)

Lyubetsky and colleagues’ 2012 *Embed3GL* method explicitly labels transfers, alongside duplications and losses, in an optimal history for a supplied gene tree and species tree. It subdivides species edges into time slices and permits a transfer only within a slice. Eq. (5) minimizes over the permitted events and subsequent states for each gene-edge and species-segment pair. Traceback gives the minimizing event labels and a mapping that can follow a transfer from one branch to another. This addresses explicit placement of transfers. Their separate exact constrained supertree guarantee applies to duplications and losses under the stated clade-set hypothesis. [Lyubetsky et al. (2012), “The second algorithm,” Eq. (5), Figures 5–6, and response 6 to Reviewer 3](https://doi.org/10.1186/1745-6150-7-48)

## Joint species inference with gene-tree uncertainty

AleRax implements the full combination in a probabilistic model. Given a sequence-derived sample of trees for each gene family, it estimates conditional clade probabilities and uses them in a dynamic program that incorporates uncertainty over gene-tree topologies. The other factor in Eq. (1) is the gene-tree probability under an explicit duplication, transfer and loss reconciliation model on the candidate species tree. Family contributions are multiplied in Eq. (2). Local rooted SPR search estimates the shared species tree, and stochastic traceback provides reconciled gene trees and summaries of individual transfer events. Section 3.2 uses this full workflow on simulations and on 5,379 archaeal gene families. [Morel et al. (2024), §§2.1–2.4 and 3.2, Eqs. (1)–(2)](https://doi.org/10.1093/bioinformatics/btae162)

With this approach, uncertain gene clades enter through alternative topologies and their estimated probabilities. The 2002 approach expresses uncertainty through bootstrap edge charges. AleRax's likelihood sum is approximated over topologies assembled from clades in the samples. The species search is a hill climb, and the undated model leaves temporal transfer constraints to further work. For time-sliced histories on supplied trees, see the exact reconciliation above. [Morel et al. (2024), §§2.1–2.3 and 4](https://doi.org/10.1093/bioinformatics/btae162) · [Lyubetsky et al. (2012), Eq. (5)](https://doi.org/10.1186/1745-6150-7-48)

The earlier catalogue packages on bootstrap-weighted reconciliation and scoring a supplied confidence set address Page's related questions. The combination here is lateral transfer, gene-tree uncertainty, and species-tree search. [PR #989](https://github.com/vltanh/phylogenetics-open-questions/pull/989) · [PR #986](https://github.com/vltanh/phylogenetics-open-questions/pull/986)

Research direction by The-Anh Vu-Le. OpenAI Codex checked the original cost, the follow-up papers, and the scopes of the transfer models. Credit for the published methods belongs to the cited authors.
