# Arbitrarily accurate parsimony reconstruction at the critical branching value

Research draft for **`roch2021.1`**, the necessity question following Corollary 1.4 of [Roch and Wang (2021)](https://doi.org/10.1214/21-ECP423). The package follows `fischer2025-perfect.3-fixing-taxon-extremum`.

## Result

The strict weighted branching condition is **not necessary at equality**. More strongly, for every desired error tolerance ε > 0, there is a full binary CFN tree whose weighted branching value is exactly 3/2 and whose maximum-parsimony root accuracy is at least 1 − ε on **every finite complete cutset**, including cutsets with unequal leaf depths.

An explicit integer parameter a ≥ 4 gives the edge correlation at depth n:

\[
\theta_n^{(a)}=\frac{3(n+a+1)^2}{(n+a)(4(n+a)+7-a)}.
\]

Every cutset has accuracy at least **1 − 3/(2a)**. Each fixed member has substitution probabilities in

\[
\left[\frac{a-3}{2a(3a+7)},\frac18\right].
\]

The lower endpoint is positive. Thus the example uses positive finite edge lengths uniformly bounded above and below for each chosen a. That bound depends on a; no common positive lower noise bound is claimed as accuracy approaches one. The case a = 4 gives accuracy at least **5/8** and substitution probabilities in **[1/152, 1/8]**.

The proof establishes a reusable invariant for unequal child messages, `0 ≤ u ≤ d` and `3d ≤ 2 + u`, and a general nonstationary barrier criterion. The family uses the exact barrier `(a − 3)/(n + a)`. Critical cut masses are bounded below on every cutset; above 3/2, level-cut masses become arbitrarily small.

**Scope:** this resolves failure of necessity at the boundary. The question with weighted branching value **strictly below 3/2** remains open here. This does not resolve the separate i.i.d.-weight question `roch2021.2`, or give a necessary and sufficient reconstruction criterion. Historical priority and publication suitability require external review.

## Files

- `docs/paper.tex`, `docs/paper.pdf`: self-contained manuscript, including the general barrier, explicit witness, arbitrary-accuracy family, and exact theorem mapping.
- `lean/CriticalFitch/Defs.lean`: finite cutsets, actual CFN channel/Fitch outcome convolution, messages, accuracy, weights, and cut masses.
- `lean/CriticalFitch/Probability.lean`, `Invariant.lean`, `Weights.lean`, `Branching.lean`, `GeneralBranching.lean`, `Family.lean`: proof drafts.
- `lean/CriticalFitch/Main.lean`: 13 statements matching every numbered manuscript result.
- `lean/palomar/CriticalFitch/`: independent Challenge, matching Solution, comparator configuration, v0.4 metadata, and submission coordinates.
- `checks/verify.py`: exact symbolic and rational verification, including independent enumeration of actual CFN edge flips.
- `lean/scripts/`: statement/definition checks, regeneration script, and elaborated-axiom audit commands.

## Verification status

**Mathematically reviewed, uncompiled Lean proof draft.** No Lean compilation, kernel acceptance, elaborated axiom audit, Comparator run, or NanoDa run is claimed. Main proof files and the Solution contain no admissions or custom axioms; the independent Challenge has 13 deliberate target holes. Standard permitted logical axioms are `propext`, `Quot.sound`, and `Classical.choice`.

Completed checks:

- Exact CFN/Fitch polynomial identities and the barycentric identity.
- All 27 ordered-vertex slack inequalities via rational Bernstein coefficients.
- Fixed and parametric barrier/weight certificates.
- All 677 cutsets of height at most 4, for each of a = 4, 5, 8, 16, 50.
- Direct enumeration of every edge-flip assignment on all nine ordered cutsets with at most four leaves, for both root states and two parameters.
- Identical shared definitions and all 13 library/Challenge/Solution signatures; absence of admissions and custom axioms in proof sources.

Run the supplemental checks from this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/check_package.py
```

The exact checker uses Python and SymPy 1.14.0. These computations check the model realization and algebra; they do not replace the proofs or establish Lean acceptance.

Lean is pinned to `leanprover/lean4:v4.37.0-rc1`; the committed manifest pins Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and its transitive dependencies. Machine-verification commands and submission coordinates are in `lean/palomar/CriticalFitch/SUBMISSION.md`. The package is prepared for submission as a **draft**; no Palomar registration, submission, or acceptance has occurred.

## Source and provenance

Sébastien Roch and Kun-Chieh Wang, *Sufficient condition for root reconstruction by parsimony on binary trees with general weights*, Electronic Communications in Probability 26 (2021), paper 55, 1–13. [Final journal DOI](https://doi.org/10.1214/21-ECP423); [author preprint](https://arxiv.org/abs/1708.02524).

The source's constant-weight threshold and Fitch recurrence are background, not claimed as new. This draft was developed with parallel research and integration agents. The source authors have not been contacted or asked to endorse the result.
