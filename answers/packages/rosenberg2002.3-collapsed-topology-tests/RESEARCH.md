# Repository and literature audit

Audit date: November 29, 2026 (user timezone).

## Original question and priority

`questions.tsv`, row `rosenberg2002.3`, asks to extend multiple-locus likelihood-ratio tests of species phylogenies to sample sizes larger than one per species using likelihood (20). It is a 2002 theoretical question in the requested gene-tree discordance / species-tree inference category. The fixed four-copy unequal allocation is the first possible nontrivial extension and has a complete tractable probability image. The practical test and failure theorem directly address the original likelihood proposal.

Primary source: Noah A. Rosenberg, *The probability of topological concordance of gene trees and species trees*, TPB61 (2002),225–247, Section5.3 and equation20. DOI https://doi.org/10.1006/tpbi.2001.1568 . Author PDF https://web.stanford.edu/group/rosenberglab/papers/Rosenberg2002-TPB.pdf . The chronological first interspecific event is essential; ordinary multi-copy unranked trees do not always determine it.

## Repository audit

- Reviewed the current 369-PR all-state title/body inventory, including older closed proposals.
- Exact-ID GitHub PR search for `rosenberg2002.3` returned no previous match.
- Searched all405 fetched remote refs in Markdown, TeX, Lean, and YAML for that ID: zero hits (git grep exit1, no error).
- Semantic PR review for Rosenberg2002 and collapsed likelihood/inversion found PR305 on the distinct parameter-identification question `rosenberg2002.2`. Its finite probability law and cubic image/inverse are credited and reproduced at the reviewed initial version, local commit `f9096e9b567b2d0bdbb1bec496589024afeb836b`, corresponding to the original published PR305 tree.
- Reference layout: `fischer2025-perfect.3-fixing-taxon-extremum`.

This is an audit of PR metadata and fetched branch contents, not a claim that every deleted branch or unreachable historic commit was searched. The new question has not been approached in the audited repository. Updating PR305 remains separate from this one-question PR.

## Literature searches and closest results

Used both search engines, prioritizing primary full texts. Queries included:

- `"collapsed gene trees" "likelihood ratio"`
- `"collapsed gene" "maximum likelihood" inconsistent`
- `Rosenberg 2002 collapsed likelihood species phylogenies inconsistency`
- `"gene tree" "unequal sample sizes" likelihood Rosenberg`
- `"coalescent" "unequal" "maximum likelihood" inconsistency multiple samples`
- `"multispecies coalescent" likelihood boundary inconsistent`
- `"Hypothesis testing near singularities and boundaries"`

Rosenberg2002 supplies the collapsed-count likelihood and arbitrary-sampling formulas. Its proposal is not presented here as new. The specific four-copy topology overlap and maximized-likelihood failure were not located in the audited sources.

Mitchell, Allman & Rhodes (2019), *Hypothesis testing near singularities and boundaries*, EJS13:2150–2193, DOI https://doi.org/10.1214/19-EJS1576 ; primary preprint https://arxiv.org/abs/1806.08458 . Full text, especially Examples2.2–2.3 and AppendixA, concerns one lineage per species. It establishes a closely related boundary-testing framework, but does not exhibit the present unequal-sampling true-interior/wrong-boundary alias. Exact binomial tests are already standard and are explicitly discussed in that paper.

Likelihood inconsistency from concatenation, branch collapsing to remove low-support edges, and richer full-genealogy likelihood methods use different observations. They are not evidence that this compressed-data profile-likelihood result was already settled. No claim is made that all coalescent maximum likelihood is inconsistent.

Hoeffding1963, DOI https://doi.org/10.1080/01621459.1963.10500830 , provides the standard bounded-sum concentration inequality. Multinomial conditioning, log-sum inequalities, binomial tails, continuity of finite-experiment power, and Borel–Cantelli are background tools.

## What is new, what is known, what remains

Claimed new scope: complete topology sign separation for this fixed allocation, explicit wrong-model closure overlap, a strict finite profile-likelihood failure certificate on an open region, and its precise uniformly-valid-testing obstruction. The exact conditional test and corrected estimator are applications of standard statistical principles to that geometry.

**Partial overall:** no arbitrary-allocation classification, no full profile-LR calibration, no unequal population-size extension, and no genealogical estimation-error analysis. The positive-length boundary cases W=6 and arbitrary limiting lengths are not classified for ML selection. The finite theorem suffices for the open-zone inconsistency claim.

Search failure does not establish novelty. Original-author endorsement and human review have not occurred. The PR explicitly credits all located prior results and separates the new claims from standard tools.
