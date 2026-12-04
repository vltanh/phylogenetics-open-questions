# Asymmetric median consensus is NP-hard for five binary input trees

Partial answer to [phillips1996.3](../../../questions/phillips1996.3.json), the fixed number of binary inputs question in Phillips and Warnow (1996), Section 9, p. 334.

For every fixed k at least five, the asymmetric median value decision problem is NP-complete even with fully resolved input trees on the same taxa. The construction uses the original value excluding unanimous splits. It also excludes a polynomial-time approximation scheme in that range unless P = NP. Three and four binary inputs remain open in this answer.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact finite checker](checks/verify.py), run with python3 checks/verify.py
- [Draft Lean definitions](lean/FiveBinaryMedian/Defs.lean) and [statements](lean/FiveBinaryMedian/Main.lean)
- [Standalone Palomar source](submission.zip), with [SHA-256](submission.zip.sha256)

The six unfinished Lean targets cover the subdivision graph and its support pairs, the binary completion, split compatibility, local capacity, amplified objective range and integer-gap transfer. The complexity-class conclusions and approximation reduction appear in the manuscript. Lean and Comparator execution were deferred. The toolchain and dependency revisions are pinned.

Cynthia Phillips and Tandy Warnow posed the original question. The-Anh Vu-Le directed the research. OpenAI Codex developed the fixed-profile construction, checks and draft formalization.
