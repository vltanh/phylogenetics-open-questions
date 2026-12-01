# Research selection and scope

Research date: 2026-11-29. Catalogue: [questions.tsv](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv). This note records selection decisions; it is not a claim that the catalogue's remaining rows are unsolved in the literature.

## Excluding previous attempts

The initial repository/history screen identified the following question IDs as previously attempted and excluded them from this run:

`allison1994.3`, `zhai2017.2`, `zhai2017.7`, `thatte2006.4`, `ukkonen1985.1`, `kobayashi1998.2`, `sate-ii.1`, `waterman1984.1`, `kececioglu1993.5`, `gusfield1993.1`, `akutsu2000.2`, `ravi1998.2`, `pevzner1992.2`, `corpet1988.1`, `gramm2003-consensus.27`.

An `open` status in the catalogue was not treated as evidence that no earlier repository attempt or later published work existed. The selected question IDs, `thorne1991.2` and `maiolo2018.1`, were assigned to different agents; no claim is made that their general mathematical ingredients are new.

## Why this question was tackled first

The 1991 question asks whether alternately fitting a fixed alignment and recomputing a maximum-likelihood alignment converges. It is older than the other productive track and has a concrete algorithmic target. The original paper's precise stopping test is equality of successive alignments, making tie handling and the existence of a fitted parameter maximum essential. Its numerical routine also needs to be distinguished from an ideal exact maximization step. See [Thorne, Kishino and Felsenstein (1991), pp. 120–121](https://pages.stat.wisc.edu/~larget/phylogeny/Thorne-Kishino-Felsenstein-JME-1991.pdf).

The tractable opportunity was to retain the published ordered ancestral-link likelihood, compress its alignment dependence into actual count features, and prove a finite bound for an explicitly specified fitting and tie rule. Merely observing that there are finitely many alignments would not be a sufficient new contribution.

## Established literature and the proposed contribution

[Brown et al. (1993), p. 293](https://www.cs.columbia.edu/~smaskey/CS6998-0412/supportmaterial/brown_classic_mt.pdf) already describes finite convergence of exact Viterbi training. [Pachter and Sturmfels (2004)](https://pmc.ncbi.nlm.nih.gov/articles/PMC528961/) develops parametric inference and polytope propagation for sequence models. These are prior foundations, not results claimed here.

The package's narrower contribution is the combination of a literal TKF91 model bridge, a six-count F81 representation with a stars-and-bars bound, its three-count equal-frequency specialization, a compact parameter treatment, and a specified canonical alignment rule. Replacement heads are counted separately from homologous mismatches; the original paper explicitly distinguishes these ancestral-link histories. The exact iteration stops at a coordinate optimum, while exhaustive fitting of the realized features gives a separate global search characterization.

The guarantee applies to exact global fixed-alignment fits on the stated parameter domain, or to the separately specified certified-error variant. Fixed base frequencies and the fixed insertion/deletion-rate ratio are part of the stated model scope. Rationalizing that ratio gives the compact square used for attainment. Boundary optima may represent limiting parameters. The result does not establish convergence of the original Nelder–Mead implementation, arbitrary changing tie choices, or convergence to a joint global optimum from every starting alignment.

## Parallel throughput decisions

The younger `maiolo2018.1` track was pursued in parallel because its length-search heuristic admitted a direct practical question: when can a dynamic program safely stop? Its concrete positive-rate PIP family and certificate have immediate algorithmic consequences. Keeping that work in a separate directory and PR preserves the distinct questions and proof obligations.

Three other tracks were stopped after bounded work: `thorne1991.5` overlapped substantial published confidence-set and graph-representation work; `chindelevitch2006.1` lacked a valid unit-cost binary-tree hardness gadget; and `chindelevitch2006.2` produced only exploratory small nonintegrality, with no broad approximation theorem. [checkpoint.md](checkpoint.md) records the sources, observations, and unresolved obstacles. No resolution is claimed for those questions.

## Review boundary

Independent source review checked the raw likelihood/count correspondence, count budgets, canonical tie argument, compactification, and relevant pinned Mathlib APIs. No Lean compilation or kernel verification was performed in this review. The package's proof audit and synchronization documents specify the submitted draft's exact status.
