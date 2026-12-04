# Asymmetric median consensus is NP-hard for three binary input trees

Answer to [phillips1996.3](../../../questions/phillips1996.3.json), the fixed-number binary input question of Phillips and Warnow (1996), Section 9, p. 334.

Asymmetric median optimization is NP-hard and its value-threshold problem is NP-complete for every fixed k at least three, even for distinct fully resolved input trees on the same taxa. Phillips and Warnow's polynomial algorithm for at most two inputs gives the other side of the dichotomy. The reduction computes the optimum exactly as a known anchor value plus a graph independence number, using the original AMT objective that excludes unanimous splits. The same reduction rules out a polynomial-time approximation scheme for this objective unless P = NP.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact finite checker](checks/verify.py), run with `python3 checks/verify.py`
- [Draft Lean definitions](lean/BinaryMedian/Defs.lean) and [statements](lean/BinaryMedian/Main.lean)
- [Standalone Palomar source](submission.zip) and [SHA-256](submission.zip.sha256)

The six unfinished Lean targets cover the subdivision and independent-set recovery, the binary profile and its support weights, the two compatibility claims, strict normalization, and optimum preservation. The manuscript gives the polynomial reduction, NP membership, and the approximation consequence. Lean and Comparator execution were deferred. The toolchain and dependencies are pinned.

Cynthia Phillips and Tandy Warnow posed the question and supplied the original graph encoding. The-Anh Vu-Le directed the research. OpenAI Codex developed the binary construction, finite checks and draft formalization.
