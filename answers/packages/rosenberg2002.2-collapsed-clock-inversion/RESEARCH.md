# Selection and prior-work audit

## Question and decision

Selected `rosenberg2002.2`, posed in Rosenberg (2002), Section 5.3, pp. 242–243: whether the three collapsed-tree counts in likelihood (20) can separate the two coalescent lengths `T3` and `T2`.

This is a longstanding, sharply specified inference question. We selected it because a complete inverse of an actual observation law gives an algorithm and an identifiable/nonidentifiable sampling-design boundary. We did not replace the observations by full gene trees or assume an arbitrary error channel.

**Status:** Partial for unrestricted prescribed sample sizes; Claimed for the complete four-copy classification, exact image/inverse, outgroup fibres, certified inversion, and the full `(2,1,q)`/`(1,2,q)` infinite family with a uniform degree-11 inverse.

## Repository audit before development

- Base: `0960bcc7ac47dc7e28b8be676aaefecac5665507` on `main`.
- Audited the question row, `drafts.tsv`, root documents, all 308 fetched remote branch trees, and all-history paths matching `rosenberg2002*`.
- The all-state PR inventory available at selection contained 286 PRs. No PR targeted `rosenberg2002.2` or `.3`.
- The root agent independently searched tracked Markdown, TeX and Lean content across all 308 remote refs for the selected question IDs; no earlier approach to `.2` was found.
- No pre-existing question directory was modified at selection. This directory addresses one question in PR #305; the November 30 continuation strengthens that same PR rather than creating a duplicate.

These are concrete repository checks at selection, not a claim that later concurrent branches cannot overlap.

## Literature examined

1. **Rosenberg (2002)**, *The probability of topological concordance of gene trees and species trees*, Theoretical Population Biology 61:225–247, [DOI](https://doi.org/10.1006/tpbi.2001.1568), [author PDF](https://web.stanford.edu/group/rosenberglab/papers/Rosenberg2002-TPB.pdf). Sections 2–3 define the chronological collapse and the demographic phases. Section 5.3 states the parameter-separation question. The paper already supplies a general probability framework; our first-event calculation is a transparent small-case derivation, not a claim to invent that framework.
2. **Allman, Degnan and Rhodes (2011)**, *Identifying the rooted species tree from the distribution of unrooted gene trees under the coalescent*, Journal of Mathematical Biology 62:833–862, [DOI](https://doi.org/10.1007/s00285-010-0355-7), [author PDF](https://www.cs.uaf.edu/~jrhodes/papers/STfromUnrootedGTs.pdf). This gives topology/branch-length identifiability from the distribution of unrooted gene-tree topologies, including multiple-sampling extensions. It does not identify parameters after reducing each genealogy to the three categories in the present question. The catalogue's partial entry correctly distinguishes these observation regimes.
3. **Author corrigendum**, [Rosenberg laboratory corrigenda](https://web.stanford.edu/group/rosenberglab/corrigenda.html). The corrections to the 2002 paper concern equations (11)–(13), reciprocal monophyly and monophyletic concordance. We rederive first-intercoalescence probabilities and use none of the corrected equations. The correction must not be silently transplanted into a different collapsing rule.
4. The author's [collapsed-tree explanation](https://xtrees.stanford.edu/collapsed-tree) confirms the connection with GLASS. Later gene-tree probability and GLASS work treats richer observations or a different combined-locus operation; neither identification from full genealogies nor species-topology recovery alone supplies this two-parameter compressed inverse.

Primary-source searches included the literal combinations `collapsed gene tree identifiability`, `collapsed gene trees likelihood T2`, `topological concordance T3 estimate`, `Rosenberg 2002 collapsed gene tree topology parameter identification asymmetric sampling`, and `collapsed coalescent identifiability Rosenberg`, together with the exact paper title and its cited later identifiability paper. Both available web search systems were used. Searches were conducted November 29, 2026, using the client date. No separate prior publication of the scoped inverse and minimum-copy classification was located. This is a documented targeted audit, not exhaustive novelty certification.

## What changed during investigation

- Verified the observed category before deriving formulas: it is the chronologically first interspecific coalescence. In particular, it cannot in general be read from an arbitrary unranked four-copy topology.
- Found that duplicating a sister yields unequal discordant probabilities with two independent contrasts. The cubic inverse is globally monotone on its physical interval; local Jacobian rank alone was not used as a substitute for a global proof.
- Found that duplicating the outgroup yields one scalar `W=6y+xy²`. Its entire fibre is explicit, and every interior point lies on an open interval of equal-law points.
- Strengthened the initial inverse to an exact image, a complete classification of all positive allocations with at most four copies, actual-time injectivity, strict modal ordering, nonzero Jacobians, and rational bisection/residual certificates.
- Considered arbitrary `(m,1,1)` sampling. A root race recursion is available, but no global two-parameter inverse for all `m` was established. We stopped that extension rather than relabel a conditional monotonicity conjecture as a solution.

## November 30 continuation: an infinite family

The user asked to continue until closure or move to other questions. We resumed the same question and PR. Exact count-state coalescent laws were computed for several asymmetric allocations. Small asymmetric Jacobians suggested global identification, but we did not infer a general theorem from positive grid samples.

For `(2,1,q)`, the root expectations close under just three pure-death eigenmodes, with rates 0, 1 and 3. This yields a uniform seven-term law, depending on `q` through two nonnegative rational coefficients. Three exact positive-coefficient secant identities prove global injectivity for every `q≥1`. Eliminating the remaining parameter gives a degree-at-most-11 polynomial; explicit sign and domain inequalities discard spurious squared roots and characterize the exact image. The implementation uses only standard-library rational arithmetic and exact Sturm isolation, including boundary equalities. This settles the whole infinite family from its original collapsed counts.

A further search in both web engines used `Rosenberg collapsed gene trees identifiability two divergence times multiple outgroup samples first interspecific coalescence`, `"collapsed" "gene trees" "identifiability" Rosenberg`, `"Rosenberg" "collapsed gene" "likelihood" "identifiability"`, and `"collapsed gene tree" "divergence times"`. The returned primary sources again led to the original likelihood discussion and richer-data methods; no matching global inverse for this compressed family was located. The original probability framework and the pure-death process remain credited background. Search absence is not a novelty guarantee.

The discovery phase was timeboxed. The remaining global claim for every asymmetric sister allocation `r≠s` is not asserted. A general count-state polynomial oracle and small positive Jacobian checks are useful starting points; proving a uniform sign/contour theorem or finding a counterexample is the next concrete gate. This package records the completed infinite-family theorem rather than a conditional general reduction.

## Remaining work

The original arbitrary-allocation classification beyond `(2,1,q)` and `(1,2,q)` is open here. In particular, deliberate downsampling of full genealogies to `(2,1,1)` is a different operation from inverting the three counts produced by collapsing all sampled copies. Further work should classify those original compressed laws, quantify statistical precision near very long branches, handle ranking errors, and give a constrained likelihood algorithm for empirical laws outside the exact image.
