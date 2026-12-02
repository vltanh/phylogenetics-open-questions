# Rate variation and imbalance in a critical two-type branching model

A single type \(A\) founder produces type \(B\) daughters, and type \(B\) produces type \(B\). Each species' birth and death rates agree. With a surviving founder, the ratio \(\rho=\lambda/\mu\) of type \(A\) and \(B\) rates determines the reconstructed shape law for every observation age. For \(1<\rho<2\) the root split is more balanced than Yule in stochastic order and the mean Colless index is lower. For \(0<\rho<1\) or \(\rho>2\) both comparisons reverse. The unmarked shape is Yule at \(\rho=1,2\). The strict conclusions extend to conditioning on the extant count alone at sufficiently young ages.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Original formulation and prior work](docs/sources.md)
- [Exact rational replay](checks/verify.py) and [results](checks/results.json)
- [Draft Lean definitions](lean/CriticalBalance/Core.lean) and [standalone Palomar source archive](palomar-source.zip)

Run `python checks/verify.py` with Python 3.9 or later. It enumerates weighted birth histories independently of the split recurrence through eight leaves, checks tail and mean comparisons through forty leaves at eight rational ratios, and compares the full unmarked laws at ratios 1 and 2 through thirteen leaves. The history calculation checks the leading birth-only regime. The manuscript establishes the all-age result by marked Poisson immigration.

The pinned Lean draft includes the birth and death kernels, the analytic split-density calculation, the shape and means, and the finite mixture comparison. Nine proofs are unfinished in `Solution.lean`. The derivation of the continuous-time density from the branching process and the waiting-time proof of the founder-loss bound are in the manuscript. Lean and Comparator compilation were deferred.

David J. Aldous posed the question. Aldous and Lea Popovic established the homogeneous fixed-age reference law from Popovic's node heights. Amaury Lambert and Arnau Mir with Francesc Rosselló supplied the Poisson clone-count and Yule mean antecedents. The repository contributors prepared this draft with OpenAI Codex (GPT-6) assistance.
