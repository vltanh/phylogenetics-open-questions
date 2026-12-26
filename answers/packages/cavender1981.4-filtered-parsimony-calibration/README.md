# Exact parsimony calibration for heterogeneous binary quartets

This partial answer to `cavender1981.4` gives the exact size of a selected-winner test in the stated stationary, ascertained binary quartet model. On a stationary asymmetric
binary quartet, let every character have its own equilibrium frequency and five
edge parameters. After removing only constant patterns, the probability that one
character supports **either incorrect split** is at most **1/3**.

For **every sample size `n` and positive gap `k`**, the probability that an incorrect
parsimony quartet wins and beats its runner-up by at least `k` steps is at most

`P(Binomial(n, 1/3) ≥ k)`.

This is the **exact worst-case size** in the closed Markov parameter model. One
fixed, independent-character model attains it for every `n` and `k`. The upper bound
also holds when each next parameter choice depends on the observed past, provided
the corresponding **conditional** character law remains the stated stationary,
ascertained Markov law. An explicit copying example shows that valid marginal laws
alone are insufficient.

## Deliverables

- [Complete submission archive](submission.zip), including the manuscript, pinned project, and checks.
- [Draft manuscript](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Concrete model definitions](lean/CavenderCalibration/Defs.lean),
  [Markov/corner proof](lean/CavenderCalibration/Model.lean),
  [adaptive probability proof](lean/CavenderCalibration/Tails.lean), and
  [actual parsimony and sharp size](lean/CavenderCalibration/Main.lean).
- [Standalone Palomar Challenge](lean/palomar/CavenderCalibration/Challenge.lean),
  [matching Solution](lean/palomar/CavenderCalibration/Solution.lean),
  [strict Comparator configuration](lean/palomar/CavenderCalibration/comparator.json),
  and [v0.4 metadata](lean/palomar/CavenderCalibration/formalization.yaml).
- [Exact calibration command](checks/calibrate.py),
  [independent graph and probability checks](checks/verify.py).
- [Literature](docs/literature.md) and [submission instructions](docs/submission.md).

## How the proof works

The true quartet is `01|23`. Each edge either retains its parent's state or
independently redraws a Bernoulli state with the character's own stationary
frequency. Expanding the five affine transition factors gives 32 edge corners.
Their actual six-vertex Markov distributions have five types. Writing
`u = π(1−π)`, the only nontrivial inequality is `2u(2−7u) ≥ 0`, valid because
`0 ≤ u ≤ 1/4`. Thus three times the probability of either incompatible split
is at most the probability of a nonconstant pattern.

Finite conditional expectation then gives exact binomial domination, including
history-dependent parameter choices. The Lean source defines parsimony by the
minimum over all four assignments to the actual two internal vertices; it proves
the split-count identities from those scores. At the sharp corner, only one wrong
split and neutral patterns remain, with conditional probabilities `1/3` and `2/3`.

## Use the calibration

The input size counts **all nonconstant columns**, including singleton patterns.
Do not use only the number of parsimony-informative columns.

```sh
python3 checks/calibrate.py 3 0 3 0 --alpha 1/20
```

The three counts correspond to `01|23`, `02|13`, and `03|12`. This example has gap
3 and exact worst-case p-value `1/27`, so the command declares the second quartet
at level `0.05`. The test is for a fixed sample size, with no optional-stopping
guarantee. The Python command is a reference implementation, not extracted Lean code.

## Scope and attribution

The binomial approach, historical extremal examples, and the constant `1/3` are
credited to prior Cavender/Felsenstein work. The equal-input/random-cluster
representation is classical. The contribution proposed for review is the uniform
combination of site-specific asymmetry, edge heterogeneity, ascertainment, and
the stated conditional dependence, together with exact selected-winner size.

Cavender’s 1981 rejection region fixes a null topology and requires that both
rivals beat it. The selected-winner test proved here requires an incorrect
quartet to beat both competitors. Root stationarity is essential. The sharp
witness uses endpoint retentions in the closed model. [Cavender 1981](https://doi.org/10.1016/0025-5564(81)90087-0)

## Verification

Lean, NanoDa, and verified con-ron accepted all 16 Palomar targets. The
native project and standalone archive pin Lean and Mathlib to v4.37.0-rc1.

```sh
python3 checks/verify.py
cd lean
lake build
```

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex developed the proof and prepared the
paper, Lean sources and checks.

Apache-2.0; see [LICENSE](LICENSE).
