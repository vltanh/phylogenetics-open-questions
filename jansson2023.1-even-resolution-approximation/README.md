# Improved approximation at every even supertree resolution

**Question:** `jansson2023.1` — determine the optimal polynomial approximation guarantees for q-MAXRTC.

This draft improves the published **absolute** guarantee at every even `q ≥ 4`, for arbitrary nonnegative rational input weights. For `q = 2h+2`, the guaranteed fraction of total input weight is

\[
\rho_q=\frac13\left(1-\frac5{(h\sqrt5+3)^2}\right).
\]

For example, the guarantee at `q=4` increases from `1/4` to approximately `0.272542486`. The algorithm handles every feasible taxon count `n ≥ q+1`. Odd resolutions retain the published `1/3−4/[3(q+1)²]` guarantee. The two-node case retains `4/27`.

The original optimal-ratio question remains **partially open**. No first weighted-approximation claim is made: Byrka et al. (2010) explicitly supplied weighted derandomization machinery. The new contribution is the even-resolution allocation and its exact practical implementation. [Original question and unweighted baseline](https://doi.org/10.1016/j.ic.2023.105082) · [Prior weighted framework](https://doi.org/10.1016/j.jda.2009.01.004).

## Deliverables

- [Five-page paper](docs/paper.pdf) and [LaTeX](docs/paper.tex).
- [Exact solver](checks/solver.py), using rational arithmetic in `Q(sqrt(5))`, returning a literal Newick tree with **exactly q internal vertices**.
- [Lean library](lean/WeightedSmall/) proving concrete template moments, weighted conditional expectations, finite laminar realization, displayed-triplet equivalence and the internal-cluster budget.
- [Independent Challenge](lean/palomar/WeightedSmall/Challenge.lean) and [Solution](lean/palomar/WeightedSmall/Solution.lean), **20 synchronized targets**, pinned dependencies, Comparator configuration, axiom-printer script and v0.4 metadata.
- [Research record](RESEARCH.md), [formal scope and verification](VERIFICATION.md), [submission instructions](SUBMISSION.md), deterministic archive and checksums.

## Reproduction

```sh
python checks/verify.py
python lean/scripts/sync_targets.py --check
python checks/solver.py checks/example.json
python checks/package.py
```

The solver input contains `taxa`, `q`, and rows `[ingroup1, ingroup2, outgroup, weight]`. A weight may be an integer or a string such as `"7/13"`; decimal inputs should also be supplied as strings. All taxa must be distinct, triplet labels must be distinct and present, and `2 ≤ q ≤ n−1`.

## Verification boundary

The Lean proof is a **mathematically/source-reviewed, uncompiled draft**. The implementation and Solution contain no admissions or custom axioms. Only the Challenge has intentional holes. Compilation, kernel replay, the axiom printer, Comparator and NanoDa were not run.

The formal statements concern actual finite laminar cluster families, their exact displayed triplets and at-most-q cluster budget. The ordinary rooted-tree/hierarchy representation is standard background; exact-q padding is the refinement operation of Jansson et al., Lemma 3.1. The Python constructor implements both and is independently checked. Runtime and bit complexity are proved in the paper; the program is not extracted from Lean. These boundaries appear in the paper and metadata as well.

Exact checks passed for 39 template moments, all 1,012 small assignments including empty groups, 440 weighted solver cases and 1,000 quadratic-field operations. Palomar files are prepared; no submission or acceptance is claimed.

The-Anh Vu-Le directed the research. OpenAI Codex developed the argument, source, formal draft and manuscript. License: Apache-2.0.
