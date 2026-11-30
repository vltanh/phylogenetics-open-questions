# Exact circular-order optimization for Noisy

**Question:** [`dress2008.4`](https://doi.org/10.1186/1748-7188-3-7), posed in 2008. Choose a circular taxon order minimizing the fraction of sites classified as noisy, then reconstruct a tree from the retained alignment.

**Result:** an exact characterization and hardness boundary for the first stage. For a binary column with exactly two ones on `n ≥ 4` taxa, the exact Noisy shuffle score is `(n − 3)/(n − 1)` when those taxa are adjacent in the circle, and zero otherwise. Thus optimal retained-site ordering is exactly a Hamiltonian-cycle edge objective. Arbitrary column multiplicities and weights become a weighted TSP instance; total soft score has the same objective up to a positive scalar.

At the source's cutoff `4/5`, deciding whether `n` columns can be retained is NP-complete even with two DNA states, no gaps, `3n/2` columns and exactly three As in every sequence. The source graph may be planar, cubic and three-connected. This is an application of the cited Garey–Johnson–Tarjan theorem, not a new graph-hardness theorem. The restriction `n ≥ 12` handles both weak and strict retention conventions.

## Contents

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex): five pages, with exact scope and attribution.
- [Lean proof library](lean/NoisyOrder/Main.lean) and [definitions](lean/NoisyOrder/Defs.lean): literal column changes, shuffle counting, cutoff boundaries, graph reduction and weighted identities.
- [Independent Challenge](lean/palomar/NoisyOrder/Challenge.lean), [Solution](lean/palomar/NoisyOrder/Solution.lean), [Comparator configuration](lean/palomar/NoisyOrder/comparator.json) and [metadata](lean/palomar/NoisyOrder/formalization.yaml): 20 synchronized targets.
- [Exact solver](checks/noisy_tsp.py), [checks](checks/verify.py), [independent literal audit](checks/independent_literal_check.py), and a [12-taxon example](examples/prism12.json).
- [Source and selection record](SOURCES.md), [verification record](VERIFICATION.md), and [submission instructions](SUBMISSION.md).

## Run

From this directory:

```sh
python checks/noisy_tsp.py examples/prism12.json
python checks/verify.py
python checks/independent_literal_check.py
python lean/scripts/sync_challenge_defs.py --check
python checks/audit.py
python checks/package.py --check
```

The solver uses the classical exact Held–Karp subset DP, after the proved column-to-edge compression. Its `O(n² 2ⁿ)` arithmetic cost makes it an exact baseline for modest taxon counts. The example retains 12 of 18 columns, each with score `9/11`; every input sequence has exactly three As. The program returns the circular order and filtered alignment. It accepts rational nonnegative site weights and repeated columns, and rejects columns outside the declared model.

## Verification and boundary

**Source-reviewed, uncompiled Lean drafts.** No solution or definition holes, added axioms or unsafe proof shortcuts are present. All 20 Challenge/Solution target headers and shared definitions match. Mathlib API signatures and mathematical arguments were inspected. Kernel checking, runtime axiom inspection, Comparator and NanoDa remain pending; the scripts do not pretend to replace them.

The package does not solve arbitrary-column optimization or justify the statistical behavior of the second tree-inference stage. Exact population shuffle scores are used; no claim is made about optimizing a newly resampled Monte Carlo objective. The paper identifies published complexity and dynamic-programming background outside the finite formal targets. Publication priority and human expert review remain unverified. No external Palomar submission or acceptance is claimed.
