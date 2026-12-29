# Source and prior work

Gupta, Zaharias and Warnow compare four hours with an estimated fixed guide
and 500 hours without a guide in Table 1 and §5, pp. 4681–4682. They report
an average of SPFN and SPFP, and the comparison uses one replicate of each
of three 1000-sequence conditions. The larger collections in their other
experiments do not replicate the 500-hour comparison. [Original paper](https://doi.org/10.1093/bioinformatics/btab555)

The BAli-Phy 3.5.0 source sets the default `alignment-max` option to
`wsum`. Bare column frequencies are counted separately from vertices
that encode emitted states. The decoder assigns frequency times column
occupancy and uses a longest-path calculation. The proof targets that
specific objective; it does not assume that Gupta et al. used every
software default. [Pinned source](https://github.com/bredelings/BAli-Phy/blob/6e653866b86f388be2609fe5d6be0425f27e6dcd/src/tools/alignment-max.cc#L494-L507)

Redelings describes joint alignment-tree inference and topology updates
in the version 3 paper. Seo, Redelings and Thorne discuss how differing
posterior decoding objectives can affect alignment summaries; their
experiment has known branch lengths and rates and uses the product
objective rather than the four-hour and 500-hour pair of protocols.
Their paper does not answer the ordering question for those protocols.
[Version 3 paper](https://doi.org/10.1093/bioinformatics/btab129),
[Seo et al.](https://doi.org/10.1073/pnas.2204435119)

The catalogue, Git history and all 1,425 PR titles and bodies retrieved
on 3 December 2026 were searched for `gupta2021.4`, the article title,
and fixed-guide and 500-hour terminology. PR #159 concerns Smirnov's
GTM tree estimation, a different fixed-guide problem. The primary-literature
search included BAli-Phy's fixed-guide large-data follow-ups, timed
co-estimation and posterior decoding, as well as the software note,
the 2022 probability-alignment experiment and the Nute et al. alignment
benchmarks. It did not locate a broader matched 500-hour comparison
reported after the original study.

The paper's companion Illinois Data Bank dataset is listed as scripts
and datasets. The archive endpoint returned HTTP 403 during this search.
The three losses used here are from the journal Table 1. This draft does
not report a reanalysis of the original posterior chains.
[Companion data citation](https://doi.org/10.13012/B2IDB-7863273_V1)
