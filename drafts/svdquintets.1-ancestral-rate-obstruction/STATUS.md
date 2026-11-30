# Research status: Claimed

## Original catalogue question

`svdquintets.1` asks:

> Whether the flattening-rank characterization of valid splits that underlies SVDQuartets holds for five taxa under the multispecies coalescent with a relaxed clock; the paper supports it only empirically, from computed site pattern probabilities.

Source: Richards, *SVDquintets: a New Tool for Species Tree Inference* (2022), Section 5, p. 14, [doi:10.1101/2022.06.01.494348](https://doi.org/10.1101/2022.06.01.494348).

## Established claim

**No**, under stationary JC69 with positive mutation rates allowed to differ between populations, including ancestral populations. A genuine split of an explicit five-taxon MSC model has rank 16. Changing just one internal population's rate suffices. The exact rational certificate is transported to literal site-pattern probabilities, so this is not a numerical rank-threshold artifact.

The manuscript strengthens the counterexample: for any rooted binary topology on at least five taxa, with freely varying positive population-specific JC rates, a two-leaf flattening generically has rank 10 precisely when the pair is a rooted cherry, and rank 16 otherwise.

## Remaining boundary

The counterexample completely refutes the universal rank-ten characterization **in the stated model**. It does not prove SVD-score reversal or estimator inconsistency; those are different questions. It does not address a restriction allowing variation only on pendant populations.

The original 2022 abstract and official metadata were inspected, but its full text remained inaccessible during both source audits. Richards' preceding thesis explicitly permits internal-population rate changes. Consequently, the claim is attached to this self-contained model and does not assert that uninspected restrictions in the full preprint have been checked.

The mathematical result is **Claimed**, not peer-reviewed or kernel-verified. The source-reviewed Lean library and independent Solution have complete proof drafts without admissions or custom axioms; compilation, kernel/axiom auditing, Comparator/NanoDa and external Palomar submission remain unperformed. Standard stochastic, graph and analytic background is separated in [the proof map](docs/PROOF_MAP.md).

## Decision

Move to a new question. Further local matrix lemmas would not improve closure of this rank-characterization question. Revisit only if the full preprint reveals a materially different model or independent review identifies a gap.
