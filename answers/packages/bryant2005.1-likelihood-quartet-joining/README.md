# Neighbor joining from quartet character likelihoods

Draft resolution of `bryant2005.1`. It accepts probability triples from quartet likelihoods, scores all possible cherries, and updates quartet weights by averaging through a merge. It recovers NJ exactly on affine transforms of quartet distance contrasts. For likelihood input the paper proves a uniform tolerance and provides an explicit binary symmetric sampling bound.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Reference implementation](checks/join.py) and [verification](checks/verify.py)
- [Draft Lean statements](lean/LikelihoodNJ/Results.lean) and [standalone archive](submission/palomar-submission.tar.gz)

Run `PYTHONDONTWRITEBYTECODE=1 python3 checks/verify.py` in this directory. The code uses Python 3.10 or newer and the standard library. Pass integer leaf labels and a dictionary of sorted quartet keys to `join`. Each triple gives the supports for the first label paired with the other three in order. For fully observed binary data, `grid_weights` gives exact fitted likelihood weights for a supplied rational fidelity grid. It takes a list of columns with one sign per leaf. The output is a three-way tuple representing an unrooted topology, along with its merge sequence. Joint branch-length fitting and a production-grade likelihood optimizer are outside the package.

Six Lean proofs remain unfinished. Lean compilation and Comparator were deferred. The manuscript credits the original question and the prior quartet weighting methods, and distinguishes the assembly result from existing algorithms.

David Bryant supplied the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the draft and checks.
