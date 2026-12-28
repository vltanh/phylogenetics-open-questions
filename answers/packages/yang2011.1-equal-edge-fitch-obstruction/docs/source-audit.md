# Primary-source and novelty audit

Audit: 29 November 2026 (America/Chicago); baseline
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Original question

Yang, Li, Dong and Grünewald (2011), *Analysis on the reconstruction accuracy of
the Fitch method for inferring ancestral states*, BMC Bioinformatics 12:18,
[DOI](https://doi.org/10.1186/1471-2105-12-18),
[publisher full text](https://link.springer.com/article/10.1186/1471-2105-12-18),
[PMC](https://pmc.ncbi.nlm.nih.gov/articles/PMC3030536/).

The full publisher text was inspected, especially the subsection on equal-branch
complete binary trees and the paragraphs surrounding Figure 1. It defines
`q=1−(N−1)p`, compares both unambiguous and ambiguous all-leaf accuracy with one
path, and extrapolates observations for 4, 5 and 20 states to arbitrary alphabet
size. The surrounding discussion says that trees are chosen large enough to
show asymptotic behavior. Thus a finite-height counterexample must not be called
a disproof of the fixed-alphabet infinite-height statement. The manuscript
preserves this distinction and keeps the catalogue status Partial.

## Earlier work and overlap

- Herbst and Fischer (2018), *On the Accuracy of Ancestral Sequence Reconstruction
  for Ultrametric Trees with Parsimony*,
  [DOI](https://doi.org/10.1007/s11538-018-0407-5). Small-alphabet positive results
  are established background; no new claim is made for them.
- Herbst, Li and Steel (2019), *Quantifying the accuracy of ancestral state
  prediction in a phylogenetic tree under maximum parsimony*,
  [DOI](https://doi.org/10.1007/s00285-019-01330-x). Its published abstract and
  available appendix identify the general-tree/coin-toss framework.
- Kaiwen Jin (2026), *A three-leaf counterexample for Fitch reconstruction under
  a molecular clock*, [registry record and source link](https://clopen.solutions/submissions/aim-paper-main-43/v1/).
  The record credits a 20-state strictly positive three-leaf clock example,
  posted 15 October 2026. It is an unrefereed claimed result with no recorded
  verification run. It does not have a complete four-leaf topology with all six
  edge matrices equal.
- Existing repository `herbst2019.2-fitch-ancestral-reconstruction` contains
  broader clock/general-tree comparisons and exact small-alphabet bounds.
  `zhang2010.1-comb-star-limits` (PR #141) treats comb limits. Both were excluded
  from this task. The selected result concerns the narrower equal-edge complete
  topology and its sharp all-alphabet boundary.

## Searches performed

All-state PR searches: `yang2011`, `zhang2010`; repository all-ref commit-message
and filename searches: `yang2011`, `complete binary`, `equilibrium interval`,
`conservation probability`, `Fitch limit`, and `ancestral`. The main-tree
ancestral reconstruction package was inspected for overlapping statements.

Web searches included the paper title plus `equilibrium`, `Fitch conservation
probability threshold states`, `Fitch equilibrium interval`, `Yang Fitch
conjecture complete binary`, `Fitch complete binary counterexample`,
`Fitch 123 reconstruction`, and the author names plus `conjecture`. Both search
engines were used; publisher/author/preprint sources were preferred. No earlier
exact equal-edge four-leaf 123-state cutoff was found. This is not an exhaustive
novelty guarantee.

The wider family audit, including already solved 1995 modeling/test requests,
is recorded in [selection-audit.md](selection-audit.md).
