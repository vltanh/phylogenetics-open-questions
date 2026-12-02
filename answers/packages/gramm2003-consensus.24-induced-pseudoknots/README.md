# Induced arc-preserving subsequences for Rivas–Eddy pseudoknots

The draft answers both algorithmic parts of Gramm's question. It gives a fixed-parameter algorithm for the two deletion budgets of LAPCS and a polynomial-time algorithm for APS. The first input needs a binary arc-complete parse with at most two runs per fragment, which includes the Rivas–Eddy class. The second annotation may be any arc matching. The algorithm preserves both the presence and the absence of arcs between retained positions.

With the parse supplied, the banded LAPCS bound is $\widetilde O(m+n(k_1+k_2+1)^8 3^{k_2})$ time. APS takes $O(n(m+1)^6+(m+1)^2)$ time, and a separate polynomial parser costs $O((n+1)^6)$ time when needed.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary sources and scope](docs/sources.md)
- [Exact finite checks](checks/verify.py) and [results](checks/results.json)
- [Pinned Lean drafts](lean/) and [standalone Palomar source](palomar-source.zip)

Run \`python checks/verify.py\` to compare the interval and boundary-mask recurrence with an exhaustive subword matcher on 7,093 deletion-budget and subsequence decisions. The checker uses a small-instance reference parser and scans arc lists. The manuscript gives the indexed query and full parser cost analysis.

The Lean project pins Lean 4.37.0-rc1 and mathlib commit \`31ce06eaadf4a200c0e1407c5f10953cf606b8f8\`. It states exactness for feasible recurrence derivations, the band, and the mask bound. Seven theorem proofs remain unfinished. Lean and Comparator compilation were deferred.

Jens Gramm posed the question. The-Anh Vu-Le directed this work. OpenAI Codex developed the result and prepared the draft and checks. A separate Codex agent reviewed the proof independently.
