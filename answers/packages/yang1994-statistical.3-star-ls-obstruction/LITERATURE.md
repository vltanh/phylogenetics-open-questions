# Source and novelty audit

Checked 29–30 November 2026.

## Catalogue question

`questions.tsv`, `yang1994-statistical.3`, records an open question about whether an incorrect tree can outperform a star under least squares in the infinite-data limit and about the contrast with maximum likelihood. It points to Yang (1994), p. 340.

This package interprets the proposed extension on arbitrary unrooted taxon sets with ordinary, unweighted squared-distance loss. It does not assert that Yang's small-tree examples are false, that his paper stated an unrestricted theorem, or that a likelihood comparison is settled.

## Original and later primary sources

1. Ziheng Yang, *Statistical Properties of the Maximum Likelihood Method of Phylogenetic Estimation and Comparison with Distance Matrix Methods*, Systematic Biology 43 (1994), 329–342. DOI: https://doi.org/10.1093/sysbio/43.3.329 (also https://doi.org/10.2307/2413672). Public abstract read at https://academic.oup.com/sysbio/article-abstract/43/3/329/1607590. It discusses a possible distinction between branch tests for likelihood and least squares. The full p. 340 was not retrieved: the publisher/JSTOR exposed metadata, and neither the author-site PDF nor the indexed CiteSeerX copy was retrievable. Therefore no precise full-text quotation or author claim beyond the checked abstract is made.

2. Tatyana Sitnikova, Andrey Rzhetsky and Masatoshi Nei, *Interior-Branch and Bootstrap Tests of Phylogenetic Trees*, Molecular Biology and Evolution 12 (1995), 319–333. DOI: https://doi.org/10.1093/oxfordjournals.molbev.a040205. Full PDF read at https://academic.oup.com/mbe/article-pdf/12/2/319/11166002/13sitn.pdf. Pages 320–321 explicitly give six-sequence examples of positive expected OLS lengths on incorrect splits and conjecture that every wrong bifurcating tree has at least one negative expected internal estimate. This prior observation is credited. Our certificate compares nonnegative metric fits with a star; it does not prove or refute their conjecture. In fact, the unconstrained OLS fit on our wrong topology has two negative twig coefficients, `-(2ε+3)/8`.

3. David Bryant and Peter Waddell, *Rapid Evaluation of Least-Squares and Minimum-Evolution Criteria on Phylogenetic Trees*, Molecular Biology and Evolution 15 (1998), 1346–1359. DOI: https://doi.org/10.1093/oxfordjournals.molbev.a025863. Standard least-squares branch fitting is background, not claimed as new.

4. Richard Desper and Olivier Gascuel, *Theoretical Foundation of the Balanced Minimum Evolution Method of Phylogenetic Inference and Its Relationship to Weighted Least-Squares Tree Fitting*, Molecular Biology and Evolution 21 (2004), 587–598. DOI: https://doi.org/10.1093/molbev/msh049. Publisher full text read at https://academic.oup.com/mbe/article/21/3/587/1079580. It distinguishes ordinary, weighted and generalized least squares. Our sharp `7/8` threshold concerns ordinary unweighted loss only.

5. Ziheng Yang, Nick Goldman and Adrian Friday, *Maximum Likelihood Trees from DNA Sequences: A Peculiar Statistical Estimation Problem*, Systematic Biology 44 (1995), 384–399. Its four-taxon likelihood example compares several resolved trees and a star with a nucleotide substitution model. The authors cite Yang’s 1994 study for why the estimated internal branch length can fail as a measure of confidence. [Primary paper, p. 387](https://citeseerx.ist.psu.edu/document?doi=d174337fb3248b274fdee0ace4b227abe23362ec&repid=rep1&type=pdf#page=4).

## Claimed scope and what remains

- The normal-cone argument and the closed-form star projection are elementary least-squares background. They support a concrete exact certificate, rather than being presented as new general optimization theory.
- The draft's research claim is the explicit classification of the sign of every crossing-profile Gram entry, its sharp taxon threshold, and the fully positive no-shared-split family with exact margins.
- A focused search found no prior statement of this particular classifier and threshold. This does not establish novelty; specialist review is required.
- Weighted and generalized loss, arbitrary statistical test calibration, the maximum-likelihood contrast, the 1995 negative-internal-estimate conjecture, and a comprehensive literature review remain outside this result.
- The verified repository work on `cavallisforza1967.12` (including PRs #492 and #515) concerns existence of an OLS fit with nonnegative branch lengths for general metric dissimilarities. Here the data come from one true tree, and the result compares an explicit wrong topology with the best star. Both results use ordinary least squares and answer different catalogue questions.
