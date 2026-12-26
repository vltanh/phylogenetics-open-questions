# Selection record — 29 November 2026

The requested scope was theoretical questions in the catalogue's **Statistical consistency and model misspecification** family. At base commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`, this family has 96 entries: 75 theoretical and 21 experimental. The theoretical entries comprise 55 open, 16 partial, 3 solved and 1 claimed.

Selection checked the main-branch question and draft catalogues, existing directories, the latest 100 pull-request titles and bodies (open and closed), and retrieved prior-work records. This is a bounded duplication and literature check, not proof of novelty.

Previously attempted questions were excluded, including:

- `susko2004.1`: fixed K80/HKY85/TN93 underestimation, [PR #11](https://github.com/vltanh/phylogenetics-open-questions/pull/11).
- `fischer2010.1` and `fischer2010.2`: bounded binary no-common-mechanism likelihood/parsimony, [PR #32](https://github.com/vltanh/phylogenetics-open-questions/pull/32) and [PR #41](https://github.com/vltanh/phylogenetics-open-questions/pull/41).
- `yang1994-statistical.3`: crossing-split least-squares classification, [PR #65](https://github.com/vltanh/phylogenetics-open-questions/pull/65).

Three distinct questions were assigned in parallel, in this initial priority order:

| Priority | Question | Reason to investigate |
| --- | --- | --- |
| 1 | `cavender1981.4` | A 1981 calibration question with a finite Markov-model extremum and a potentially useful exact test. |
| 2 | `britton2007.2` | A 2007 approximation question admitting explicit quartet likelihoods and exact resampling calculations. |
| 3 | `scotland2015.2` | A 2015 expectation-to-probability gap with consequences for an unbounded family of trees. |

Each question is delivered as its own directory and pull request, following `fischer2025-perfect.3-fixing-taxon-extremum`. No catalogue row is marked solved by this batch. Mathematical scope, prior work, and remaining questions are recorded in the individual manuscript and README.

## Verification terminology

The deliverables are research drafts. Mathematical arguments and Lean source are reviewed, and independent finite checks are supplied. Lean compilation, elaboration, kernel checking, Comparator, and NanoDa are not run. A structurally prepared Palomar package is not a submission or acceptance, and source review is not kernel verification.

## This question

The main route is an explicit family of arbitrary-size binary trees with disjoint balanced four-leaf subtrees. Three random characters suffice for an exponentially decaying upper bound on the true tree's maximum-parsimony probability, even with one signal character per internal split. The taxon count grows; this is not a fixed-tree iid inconsistency theorem.

A broader orbit-symmetry route was investigated and not promoted as a new result. Fischer, Galla, Herbst and Steel (2014), DOI [10.1016/j.ympev.2014.07.010](https://doi.org/10.1016/j.ympev.2014.07.010), already establish same-shape relabeling symmetry and discuss asymptotic uniqueness for purely random data. The chosen result instead treats a fixed number of noise columns with a complete, growing collection of error-free split characters. A uniform result over arbitrary tree shapes and the original paper's full joint parameter regime remains a separate question.

