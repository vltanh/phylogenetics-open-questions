# Potts reconstruction across non-divisible alphabets

A balanced lumping and an independent reset mixture give a finite-depth comparison under the explicit signed eigenvalue condition in the paper. This permits non-divisible alphabets and improves on first rounding up to a divisible alphabet in the ferromagnetic case. At the same eigenvalue, the paper proves a one-level comparison for each root pair and a finite recursive certificate for all sufficiently large positive-parameter alphabets.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Original formulation and prior work](docs/sources.md)
- [Exact calculator and replay](checks/verify.py) and [results](checks/results.json)
- [Pinned Lean draft](lean/PottsAlphabet/Core.lean) and [standalone Palomar source](palomar-source.zip)

Run `python3 checks/verify.py --certificate 64 1/9 141 1 4 11/20 49/20000` to reproduce the below-Kesten–Stigum certificate. The arguments are branching, eigenvalue, target alphabet cutoff, block height, threshold, true-positive lower rate and false-positive upper rate. Run `python3 checks/verify.py` for all exact replays. The program truncates its count distribution by keeping all terms at and above the threshold in one slot.

The same-eigenvalue conjecture remains open here for arbitrary non-divisible alphabet pairs. The obstruction to sitewise recoding concerns one fixed map applied independently to every vertex. It does not constrain arbitrary postprocessing of a full ordered boundary.

The Lean draft has nine unfinished proofs. It states the sharp reset criterion, boundary kernel conclusions, uniform-root recoding obstruction and exact certificates using finite probabilities. Lean and Comparator compilation were deferred.

Elchanan Mossel and Yuval Peres posed the conjecture. Mossel supplied the independent-reset and large-alphabet percolation antecedents. OpenAI Codex developed this draft and its exact checks under The-Anh Vu-Le's direction. A separate Codex review checked the mathematical proof.
