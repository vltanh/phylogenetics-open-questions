# When a BAli-Phy alignment can be accurate before the chain mixes

A [draft paper](docs/paper.pdf) for `gupta2021.1`, the question posed by
Maya Gupta, Paul Zaharias and Tandy Warnow in §6 of their 2021 BAli-Phy
study. The paper gives deterministic residue and sum-of-pairs error
bounds for the v3.5.0 decoder. The bounds depend on the retained
whole-column frequencies. A reversible two-mode chain produces exact
decodes with high probability even while the scalar ESS is arbitrarily
small and the alignment marginal is far from stationarity.

The paper identifies a mechanism that can produce the reported pattern.
How much it explains in the original runs remains open. The publisher's
article, the pinned BAli-Phy C++ and Perl code, and the Illinois Data Bank
listing were checked. The deposited per-iteration traces were unavailable
for this analysis. [Source question](https://doi.org/10.1093/bioinformatics/btab555) ·
[Decoder implementation](https://github.com/bredelings/BAli-Phy/blob/6e653866b86f388be2609fe5d6be0425f27e6dcd/src/tools/alignment-max.cc#L489-L507) ·
[Study archive](https://databank.illinois.edu/datasets/IDB-7863273)

[TeX](docs/paper.tex) and [PDF](docs/paper.pdf) are included. Run
`python checks/verify.py` to reproduce the 20,319 exhaustive small
decoder/reference cases, the recombinant-path example, and the exact
two-mode probability identities. The checks use rational arithmetic.

## Lean and Palomar

[Standalone source archive](submission.zip) contains the pinned Lake
project, Challenge, Solution, Comparator, metadata, manuscript, and
checks. The repository copy of the project is in [lean/](lean/).
Lean compilation and Comparator were deferred. Four library proofs
are open. See the [proof inventory](docs/REPORT.md).

OpenAI Codex developed the argument and prepared the manuscript, code,
and checks under the research direction of The-Anh Vu-Le. The manuscript
credits the authors of the question, the decoder and the earlier work.
[Credits](docs/CREDITS.md)
