# Fixed-parameter signed breakpoint medians with unequal and repeated content

For a profile of signed linear words with fixed terminal markers, this draft gives an exact algorithm for a median under full-adjacency symmetric difference and optimal independent within-family copy matchings. Median copy counts are prescribed within, or optimized over, the observed per-family ranges. For doubled total cost budget $D$ and $R$ input occurrences from repeatable families, the time bound is $O^*(4^D R^R)$, or $O^*(2^D R^R)$ with prescribed contents. Without repeated families the algorithm is fixed-parameter in $D$ alone.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source comparison](docs/sources.md)
- [Exact finite checks](checks/verify.py) and [results](checks/results.json)
- [Draft Lean project](lean/) and [standalone Palomar source](palomar-source.zip)

Run `python checks/verify.py` from this directory. An independent exhaustive reference enumerates signed words and partial position matchings. The verifier compares feasibility and witnesses on 2,415 two-input profiles, 1,771 three-input profiles, and separately covers both exchange obstructions and a prescribed repeated inventory. The implementation memoizes the subset recurrence.

The Lean source is pinned to Lean 4.37.0-rc1 and mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Its eight theorem proofs are unfinished. It states the algorithm's decision and witness properties and the principal counting bounds. Runtime accounting and memoization are in the paper and Python. Lean and Comparator compilation were deferred.

Jens Gramm posed the question. The-Anh Vu-Le directed this work. OpenAI Codex developed the result and prepared the draft and checks, with an independent Codex agent review of the mathematical argument.
