# Neighbor joining from quartet character likelihoods

Draft resolution of `bryant2005.1`. It accepts probability triples from quartet likelihoods, scores all possible cherries, and updates quartet weights by averaging through a merge. It recovers NJ exactly on affine transforms of quartet distance contrasts. For likelihood input the paper proves a uniform tolerance and provides an explicit binary symmetric sampling bound.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Reference implementation](checks/join.py), [topology checks](checks/verify.py), and [independent likelihood and representative oracles](checks/independent.py)
- [Lean proofs](lean/LikelihoodNJ/Results.lean), [Comparator](lean/palomar/LikelihoodNJ/comparator.json), and [standalone archive](submission/palomar-submission.tar.gz)

Run `python3 checks/verify.py` and `python3 checks/independent.py` from this directory. The reference code uses Python 3.10 or newer and the standard library. Pass integer leaf labels and a dictionary of sorted quartet keys to `join`. Each triple gives the support for the first label paired with each of the other labels in order. For fully observed binary data, `grid_weights` gives exact fitted likelihood weights on a supplied rational fidelity grid. It takes columns with one sign per leaf. The output of `join` is an unrooted topology and its merge sequence.

From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. Lean proves the exact NJ score and merge identities, the off-path component bound, the robust stage comparison, the averaging step and binary quartet distribution separation. The manuscript proves the tree-level induction and concentration bound and derives the certified fitting grid.

David Bryant posed the question. Mihaescu, Levy and Pachter developed the quartet distance contrast. Ranwez and Gascuel studied normalized quartet likelihoods. Zhou and colleagues developed the global quartet matrix method. Xin, Ma and Zhang developed weighted quartet joining. The-Anh Vu-Le directed the research.
