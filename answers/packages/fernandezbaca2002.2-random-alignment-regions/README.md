# Random parametric alignment regions

The draft bounds the expected number of parametric global alignment regions for independent uniform length-$n$ words on $q$ letters. The deterministic bound is $2+\min\{L,(32nL)^{1/3}\}$ for longest common subsequence length $L$. It improves the mean upper bound to $O(n^{7/12})$ at $q\asymp\sqrt n$, one of the original paper's test regimes. At $n^2/q\to\lambda>0$, the count has a nondegenerate Poisson-point functional limit. The fixed-alphabet order and concentration conjecture remains open.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary sources and scope](docs/sources.md)
- [Exact finite checks](checks/verify.py) and [results](checks/results.json)
- [Pinned Lean drafts](lean/) and [standalone Palomar source](palomar-source.zip)

Run \`python checks/verify.py\` to replay the exact word-pair comparisons, singleton and corner checks, small length expectation polynomials, and two-point envelope classifications. Independent grid-score DP and match-chain calculations are compared on 8,744 ordered word pairs. The checker uses the Python standard library.

The Lean project pins Lean 4.37.0-rc1 and mathlib commit \`31ce06eaadf4a200c0e1407c5f10953cf606b8f8\`. It specifies the counting, finite asymptotic, and probability limit statements. All eleven theorem proofs remain unfinished. Lean and Comparator compilation were deferred.

David Fernández-Baca, Timo Seppäläinen, and Giora Slutzki posed the question. The-Anh Vu-Le directed this work. OpenAI Codex developed the result and prepared the draft and checks with AI assistance.
