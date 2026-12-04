# Exact reference distance reuse for bootstrapped constrained neighbor joining

Munch et al. propose a reference distance cache and a profile-HMM alignment of each query. Fixed column coordinates let the reference cache serve whole bootstrap attempt schedules, including replacement draws after an invalid attempt. The package gives exact counts, a packed representation for weighted queries, and a lower bound for arbitrary schedules and sufficiently long reference alignments. It leaves the cost of constrained neighbor joining across millions of distinct references open. [Munch et al. (2008), §2 and p. 4001](https://doi.org/10.1098/rstb.2008.0169)

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Reference kernels](code/cache.py) and [synthetic verifier](checks/verify.py). Run **python -B checks/verify.py** with Python 3.10 or newer from the package root. The input query has already been mapped to the fixed profile coordinates. The code computes exact K2P counts and compares them with direct resampling.
- [Draft Lean](lean/) with seven statements and four unfinished Solution proofs. Lean elaboration, compilation and Comparator were deferred. HMM alignment, K2P monotonicity, bootstrap validity law, storage lower bound and constrained NJ are discussed in the manuscript.
- [Standalone Palomar source archive](submission.zip) and [SHA-256](SHA256SUMS). The archive includes the manuscript, Python checks and exact Lean dependency pins.

The original source code is cited by pinned revision. BOLD and SEPP supply prior profile HMM mappings. APPLES and its later bootstrap use reference-tree placement, which has a different optimization target from the source's constrained tree search. [Pinned SAP source](https://github.com/kaspermunch/sap/tree/fa3f8afcbfc6c24206706420271ff61eb6903eb4) [APPLES support](https://doi.org/10.3390/biology11081212)

The-Anh Vu-Le directed the research. OpenAI Codex assisted with reasoning, documentation, verification and Lean drafts.
