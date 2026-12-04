# Recovering base-normal networks under a single-switch Markov model

Willson asked for reconstruction when characters follow a Markov process. This draft proves finite-block identifiability for his normal base-set networks with an observed root, a common unknown two-state mutation fidelity, and a stationary inheritance process that changes at most one retained hybrid parent between consecutive sites. It recovers the directed network, including unsampled vertices. The proof allows hybrids of any indegree.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Original formulation and prior work](SOURCE_AUDIT.md)
- [Draft Lean statements](lean/MarkovSwitching/Main.lean)
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run `python3 -B checks/verify.py` for the exact synthetic tests. The structural decoder takes already identified state emission correlations and the off-diagonal support of the hidden transition matrix. To call it directly, pipe a JSON object into `python3 checks/solve.py`. Include the distinguished label `root`, a list `labels`, a list `emissions` with one list of triples `[label1, label2, "rational correlation"]` per state, and `transition_edges` as pairs of zero-based state indices. It returns a rooted arc set on new integer vertex names, the map from observed labels to vertices and the squared fidelity if there is an arc. Its input must follow the structural model in the paper. The finite-block statistical reduction uses the published HMM identification theorem.

The draft Lean states eight results and leaves their proofs unfinished. The Lake manifest pins all revisions. Lean and Comparator compilation were deferred.
