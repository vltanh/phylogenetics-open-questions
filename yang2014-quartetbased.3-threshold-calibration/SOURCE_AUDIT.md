# Selection and source audit

Date: 2026-11-29. Question: `yang2014-quartetbased.3`.

## Source fidelity

- Yang, Grünewald, Xu and Wan, *Quartet-based methods to reconstruct phylogenetic networks*, BMC Systems Biology 8:21 (2014), DOI [10.1186/1752-0509-8-21](https://doi.org/10.1186/1752-0509-8-21).
- Read the publisher full text and PDF. The algorithm on PDF p.9 removes **nontrivial** full splits whose weights are **less than** `c%` of the average **reconstructed trivial full-split weights**. The future-work statement is on p.10.
- On four taxa, the three algorithm variants have identical inputs and no larger-split recursion. The pendant update is a minimum of three triplet-minus-quartet terms.
- The article concerns implicit split networks. This draft does not reinterpret it as an explicit species-network identifiability theorem.

## Prior work and duplicate check

- Repository `questions.tsv`, reference directory, and the available PR inventory were checked. No prior package for this question was found in that inventory.
- Searches used the literal phrases `QuartetSuite threshold`, `QuartetS threshold mutation`, `QuartetA threshold`, and the source question; primary literature was reviewed when it overlapped.
- Felsenstein (1978), DOI [10.1093/sysbio/27.4.401](https://doi.org/10.1093/sysbio/27.4.401), is the established source for positively misleading parsimony. Its result is not claimed as new here.
- Su and Townsend (2015), DOI [10.1186/s12862-015-0364-7](https://doi.org/10.1186/s12862-015-0364-7), already derive quartet informative-pattern probabilities with unequal branch lengths under reversible models and analyze their utility. The draft expressly credits that work and confines the contribution to the Yang normalization, complete filter calibration and deterministic error optimization.
- No later primary paper was located that gives the same pendant-normalized cutoff interval and score-box radius. This is a limited novelty check, not a certified exhaustive literature survey.

## Established and open

Established in the draft: exact source normalization as residual events; all successful cutoffs for any four-state site law with positive mean; explicit full-JC formulas and arbitrary-five-fidelity feasibility boundary; exact error-box cutoffs and optimal supremal radius; an exact-rational calculator.

Open: arbitrary-taxon recursive reconstruction, full-network consistency, choosing the true topology from data, general reticulation/ILS calibration, and dependence-aware probabilistic confidence bounds. The single-class JC boundary is not asserted for mixtures; mixtures are evaluated from their pooled event probabilities.

The result is deliberately marked **partial**. It is stronger than a numerical counterexample but does not settle the authors' full proposed program.
