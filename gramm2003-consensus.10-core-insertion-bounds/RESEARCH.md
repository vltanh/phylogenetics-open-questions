# Selection and prior-work audit

Date: 2026-11-29 (America/Chicago). Target: **gramm2003-consensus.10**.

## Repository screen

Pinned main commit: `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The inventory included 307 branch names and root-directory scans of 16 broadly named research/theory branches, in addition to the main tree and 286 PR records. No selected-question directory was found. These are search observations, not a guarantee that unpublished work does not exist.

The coordinator retrieved the complete main-branch tree and all 286 available pull requests, including open and closed work. Main and prior-PR quartet packages were searched by exact identifiers and semantically by pruning, lower bounds, core, insertion, MQI and minimum quartet inconsistency. Searches for the exact target returned no PR. The branch-name search for `gramm` returned only an unrelated normalized sum-of-pairs alignment branch.

Excluded existing work includes `chor2001.1` exact subset algorithms, `chor2001.2` alternative parameters/fixed error fractions, `chor2001.3` above-average optimization, `gramm2003-consensus.13`, `ng2000.1/.2/.3`, `bryant2001.1`, `alon2014.4`, `bonet2012.1`, `wqmc.3`, and the `lafond2019` consensus constructions. None is repackaged here.

## Older candidates screened and parked

| Question | Finding | Decision |
| --- | --- | --- |
| `gramm2001.1`, `gramm2003-fixedparameter.1`, `gramm2003-consensus.6` | General MQI approximation remains difficult; the 2002 Della Vedova–Jiang–Li–Wen abstract already studies cleaning bounds and conjectures an O(n) greedy approximation. | No unsupported approximation claim; parked. |
| `gramm2001.5`, `gramm2003-fixedparameter.5` | Kernel existence follows from published low-error exact algorithms, as already recorded in the catalogue. | Do not present a standard corollary as a new discovery. |
| `gramm2003-fixedparameter.7`, `gramm2003-consensus.14` | Above-linear-threshold FPT follows from Wu–You–Lin 2006 by splitting on whether the added parameter exceeds n. The catalogue already records the deduction. | Excluded from new work. |
| `gramm2001.6` | Later parameterized algorithms improve the 2003 search-tree bound, including the 2026 Lin preprint. | No re-claim of those improvements. |
| `wu2006.1` | A polynomial algorithm at quadratic error budgets was not established by this audit or work. | Parked; no finite experimentation passed off as resolution. |
| `gramm2003-consensus.10` | Specific weighted lower-bound/search pruning direction remains suitable; no previous repository attempt located. | Selected. |

## Primary sources checked

1. **Gramm 2003 dissertation**, §6.7 Question 2, p.106: [full text](https://d-nb.info/973911271/34). This is the exact source question.
2. **Gramm–Niedermeier 2003**, [DOI](https://doi.org/10.1016/S0022-0000(03)00077-1). Complete MQI, weighted variants and all-solution capabilities are prior work.
3. **Wu–You–Lin 2005**, [DOI](https://doi.org/10.1007/11557067_6), [author-paper PDF mirror](https://citeseerx.ist.psu.edu/document?doi=cfde9bcdde2b7e5abcff47b39d251a10b2625411&repid=rep1&type=pdf). Theorem 2 is the anchor conflict-count bound, Theorem 3 credits the earlier >3k incidence rule, Theorems 4–5 concern split fixing and hard inference. Section 3 gives their lookahead policy. None is claimed new here.
4. **Della Vedova–Jiang–Li–Wen 2002**, “Approximating Minimum Quartet Inconsistency (Abstract),” [paper](https://citeseerx.ist.psu.edu/document?doi=6ffd50c13261feb8feb9ec5a736278510380599f&repid=rep1&type=pdf). It gives cleaning-based approximation bounds and a conjectural greedy O(n) algorithm; this work does not solve that conjecture.
5. **Cooper et al. 2010**, “Soft arc consistency revisited,” [DOI](https://doi.org/10.1016/j.artint.2010.02.001), [author PDF](https://miat.inrae.fr/degivry/Cooper10a.pdf). Cost-function lower bounds, finite min-sum elimination and incremental constraint filtering are established general machinery. Their invention is not attributed to this note.
6. **Mai–Mirarab 2022**, “Completing gene trees without species trees in sub-quadratic time,” [DOI](https://doi.org/10.1093/bioinformatics/btab875). Single-query and multi-reference quartet placement are solved there; general multiple-query optimization is distinguished. Our selected objective discards all interactions involving two or more outside taxa and optimizes that exact support class.
7. **Lin 2026**, [arXiv:2611.01569](https://arxiv.org/abs/2611.01569). Its subexponential algorithm belongs to the audit of worst-case-search candidates; no theorem from it is used in our proof.

Searches included exact MQI approximation/kernel/lower-bound phrases, quartet insertion lower bounds, quartet core optimization, conditional weighted quartet pruning, and soft arc-consistency links. Search engines and source availability are not exhaustive. The proposed application and packaging may overlap undiscovered work; historical novelty requires specialist review.

## Established and remaining

Established mathematically: simultaneous independent insertion for a fixed core; exact core-selected optimization; rational baseline handling; sound budget exclusions; larger-core hierarchy; finite affected-center characterization and O(n) row-update algorithm; arbitrary-size weighted exact example. The Python reference independently reconstructs attaining trees.

Remaining: useful automatic core selection; combinations without double counting; robust integration in a mature exact MQI solver; empirical performance; general approximation or kernel improvements. The full source question is **Partial**.
