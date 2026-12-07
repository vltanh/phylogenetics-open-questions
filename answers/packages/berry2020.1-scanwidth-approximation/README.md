# A polynomial-time approximation for edge scanwidth

For [Berry, Scornavacca and Weller’s question](../../../questions/berry2020.1.json), the draft gives a polynomial-time worst-case approximation factor of $O(\sqrt n\log^2(n+1))$ for rooted simple DAGs on $n$ vertices. For bounded outdegree the factor is $O(\log^2(n+1))$. The algorithm returns a canonical tree extension. A constant factor remains open.

A largest-child-last traversal of an optimal tree extension bounds directed cutwidth in terms of scanwidth and outdegree. The outdegree inside a biconnected block is at most squared scanwidth. Applying a Minimum Storage approximation separately to each block gives the stated factors. [Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex)

## Sources

- Berry, Scornavacca and Weller pose the question in §1, p. 521. Their networks include arbitrary tree-node outdegree and reticulation indegree. Proposition 1(a) identifies the optimum over orders with the optimum over tree extensions. [Original paper](https://doi.org/10.1007/978-3-030-38919-2_42)
- Holtgrefe, van Iersel and Jones describe canonical extensions in §2.3 and give the block decomposition in Theorem 3.2 and Corollary 3.3 and exact algorithms in Corollaries 4.12–4.13. Theorem 5.4 bounds the running time of cut splitting, and §6.4 reports empirical ratios. [Published paper](https://doi.org/10.1016/j.jcss.2026.103802) · [Author manuscript](https://arxiv.org/html/2403.12734v2)
- Anand’s Theorem 6.1 gives a polynomial-time $O(\log n)$ approximation for Minimum Storage. The objective counts arcs leaving a topological prefix. [Preprint, version 2](https://arxiv.org/html/2610.17237v2#S6)

## Executable and formal checks

The [Python reduction](checks/scan.py) accepts a supplied Minimum Storage backend. It validates the rooted simple DAG and backend order, glues the block orders, and constructs a canonical extension. The checks use exact small-instance backends and independent layout oracles.

    python3 -B checks/verify.py
    python3 -B checks/verify_independent.py
    python3 -B checks/package.py --check

The [Lean declarations](lean/palomar/ScanApprox/Solution.lean) cover the canonical extension, the lower cutwidth comparison, the logarithmic halving bound, and the exact block outdegree inequality. They derive the factors for a block from a supplied Minimum Storage guarantee and the upper cutwidth comparison. The manuscript proves the largest-child-last upper comparison and uses the published block gluing. The [standalone archive](palomar-submission.zip) pins Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. [Checksum](palomar-submission.zip.sha256) · [Comparator configuration](lean/palomar/ScanApprox/comparator.json)

The-Anh Vu-Le directed the research.
