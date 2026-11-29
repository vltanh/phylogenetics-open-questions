# Identifiability at arbitrary hybrid degree

**Continuation verification:** the extended Lean library and all eight Palomar targets compile. A complete audit checks 343 declarations and permits only `propext`, `Classical.choice`, and `Quot.sound`. The independent clean-copy comparator and Nanoda check for the extension remain pending. See [continuation status](checks/CONTINUATION.md); the accepted five-target baseline remains separately recorded at commit `0ab87c4`.

**Catalogue question:** `willson2012.1`. **Scope:** all-degree length recovery with specified inheritance; joint recovery with unknown inheritance from an observable rank certificate; a structural sufficient condition using exclusive private forks; and complete unknown-inheritance fibers for a star scaffold.

## Result

On a supplied finite rooted normal network, **every arc length is identifiable from tree-average distances when the root is observed and all positive inheritance probabilities are supplied**. Hybrid indegrees, hybrid outdegrees, and the arrangement and number of hybrids are unrestricted. Incoming hybrid arcs have length zero; remaining lengths may be zero. Unobserved normal vertices must have at least two children.

The graph hypotheses are explicit: every nonroot vertex has a parent, every unobserved vertex has a child of indegree one, and distinct parents of the same vertex are incomparable by ancestry. Normal descendant witnesses are constructed from these hypotheses in Lean; their existence is not an extra assumption.

This extends the specified-inheritance portion of Willson's 2012 theorem beyond two-parent, one-child hybrids and permits nonuniform known probabilities. With unknown inheritance, the new theorems below give joint recovery under an explicit observed rank condition, and prove that condition for a class defined entirely by graph paths and positive private edge lengths. Universal joint identifiability on every normal network is not claimed. The graph and root observation are supplied, and incoming hybrid lengths are fixed to zero.

[Draft paper](docs/paper.pdf) · [Paper source](docs/paper.tex) · [Known-inheritance theorem](lean/HybridIndegree/Displayed.lean) · [Unknown-inheritance theorems](lean/HybridIndegree/PrivateForks.lean) · [Joint recovery algorithm](infer_parameters.py)

## Proof and algorithm

Let `K(u,v)` be the expected length common to the two root paths. Observed distances determine it on the observation set:

\[
K(x,z)=\frac{d(0,x)+d(0,z)-d(x,z)}2.
\]

For each vertex choose an observed descendant reached entirely through indegree-one vertices. If `h` is hybrid, `p` is one of its parents, and `x_q` and `y` are normal witnesses for its parents and for `h`, then

\[
K(p,p)=\frac{K(x_p,y)-\sum_{q\ne p}\alpha_{hq}K(x_p,x_q)}{\alpha_{hp}}.
\]

A normal vertex with two normal children has height equal to the covariance of their witnesses. Every remaining unobserved normal vertex has a hybrid child, so the displayed formula applies. Hybrid heights are weighted averages of parent heights. Each normal incoming length is the difference of two recovered heights.

The finite displayed-tree law is defined directly by nested sums over independent parent choices. The Lean source proves its expected matrix equal to the recursive covariance kernel before applying the inverse argument. The main statement uses this explicit tree-average law rather than assuming the recurrence or an injectivity certificate.

`infer_lengths.py` implements the inverse with exact rational arithmetic and the Python standard library. It validates the graph conditions and reports an exact forward residual.

```sh
python checks/verify.py
python infer_lengths.py checks/example.json
```

Input is JSON with topologically ordered `parents`, corresponding `probability`, an `observed` list containing vertex zero, and a `distances` matrix on that observation list. Rational numbers may be strings such as `"2/7"`. The included example demonstrates interacting hybrids and a hybrid with two children. The implementation is not extracted from Lean.

## Recovering unknown inheritance

Let a hybrid `h` have `k` parents. Choose normal observed witnesses `x_j` for its parents and `y` for the hybrid. An observed vertex `z` is external if none of these parents is its directed ancestor. Such a vertex gives the observed equation

\[
K(z,y)=\sum_j\alpha_{hj}K(z,x_j).
\]

Together with normalization, these equations form a linear system. If `k` selected rows give a nonsingular matrix `M`, the probabilities are `M⁻¹b`. Both the coefficients and the determinant certificate are calculated from observed distances. Once every hybrid's probabilities are recovered, the length inverse above applies. This is a sufficient certificate; failure of this rank test does not prove nonidentifiability by every method.

The second theorem needs **no rank assumption**. For each parent `p_i`, suppose an ancestor `s_i` has two distinct normal children: one leads by a normal path to `p_i`, and the other leads by a normal path to an observed side vertex `z_i`. Require `s_i` not to be ancestral to any other parent, and its incoming edge to have positive length. Then the matrix `K(z_i,x_j)` equals the covariance Gram matrix `K(s_i,s_j)`. The fork vertices are pairwise incomparable. Removing their incoming weights leaves a positive semidefinite displayed-tree covariance, so restoring the positive private diagonal makes the matrix positive definite. All unknown inheritance probabilities and lengths are therefore identifiable, including against competitors whose fork weights may be zero.

This structural theorem requires a fork on every parent branch. Willson's binary condition uses a side configuration on at least one branch. The general rank theorem can use normalization plus fewer side observations when they provide independent rows; the structural result is a sufficient class, not a characterization of all identifiable networks.

`infer_parameters.py` uses only `parents`, `observed`, and `distances`; it does not take inheritance probabilities. It finds external observations, selects independent rows by exact Gaussian elimination, reports their determinants, recovers the probabilities and lengths, and checks the forward residual.

```sh
python checks/verify_unknown.py
python infer_parameters.py checks/unknown-example.json
```

The included example has three interacting hybrids of indegrees 3, 4, and 2. Its exact determinant certificates are `28/121`, `-252/1331`, and `-4/165`; the recovered model has residual zero. Independent checks also cover indegrees 2–30 and correctly report the nonidentifiable star below as lacking this certificate. The Python implementation is not extracted from Lean.

## What unknown inheritance leaves unidentified

For a star scaffold with parent stems `a_i`, witness pendants `b_i`, hybrid terminal length `c`, and unknown probabilities `α_i`, the entire observation fiber is determined by

\[
R_i=a_i+b_i,\qquad S_i=\alpha_i a_i,\qquad c.
\]

Every positive point in that fiber is obtained by choosing `β_i > 0`, `Σ β_i = 1`, and setting

\[
a'_i=S_i/\beta_i,\qquad b'_i=R_i-S_i/\beta_i,\qquad c'=c.
\]

These lengths are positive exactly when `β_i > S_i/R_i` for every parent. This is an exhaustive fiber characterization of the displayed algebraic observation map. Lean uses these star-distance formulas as its model; it does not separately embed the scaffold into the general `Network` type and derive the formulas there. The main arbitrary-degree theorem does include its direct displayed-tree bridge.

## Lean and Palomar

The project is pinned to Lean `v4.37.0-rc1` and Mathlib at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```sh
cd lean
lake exe cache get
lake build
python scripts/sync_challenge_defs.py --check
lake env lean scripts/Audit.lean
bash scripts/compare_clean.sh
```

The baseline Challenge imports only Mathlib and reproduces the original shared definitions. UnknownChallenge imports that independent Challenge and Mathlib, and copies the new shared definitions. Their eight `sorry` placeholders are deliberate problem statements. Neither Solution imports a Challenge. The library and Solutions contain no proof placeholders. The audit rejects every axiom except `propext`, `Quot.sound`, and `Classical.choice`.

| Paper content | Lean declaration |
| --- | --- |
| Explicit independent-parent expectation | `treeExpectation`, `expectation_kernel`, `treeAverageDistance_eq` |
| Normal witnesses exist | `NormalNetwork.exists_normal_witness` |
| Hybrid witness identity and inverse | `NormalNetwork.hybrid_witness_identity`, `hybrid_parent_recovery` |
| All-degree identifiability | `normal_network_tree_average_identifiable` |
| Explicit unknown-inheritance inverse | `external_rows_recover_inheritance` |
| Joint recovery from an observed determinant | `unknown_inheritance_from_observed_rank` |
| Positive private covariance | `incomparable_kernel_posDef` |
| Joint recovery from exclusive private forks | `unknown_inheritance_from_private_forks` |
| Complete star fibers | `StarParameters.observe_eq_iff`, `fiber_reweight`, `observe_reweight` |
| Exact positive domain of each fiber | `StarParameters.positive_reweight_iff` |

**Verification status (accepted five-target baseline):** all verification gates passed on 29 November 2026 for source commit `0ab87c4033f4aa7d477e52c4dced5317f3f02c90`. The full Lean library, independent Solution, and standalone Challenge compile with the pinned toolchain. The audit checks 238 declarations, including the five Palomar targets, and permits only `propext`, `Classical.choice`, and `Quot.sound`; its output is recorded in [checks/lean-axioms.txt](checks/lean-axioms.txt). Shared-definition parity and exact-rational implementation checks pass (29 tested indegrees, one interacting network, and an unknown-inheritance collision). Palomar's independent comparator accepts all five statements and proofs after rebuilding from a fresh project copy with the normal sandbox; both Nanoda and Lean's default kernel accept the Solution. The PDF builds and has been visually reviewed. See [checks/VERIFICATION.md](checks/VERIFICATION.md) for the immutable CI evidence and reproduction commands. No submission has been made.

## Sources and remaining work

- [Willson (2012), Theorem 4.1 and Section 6](https://doi.org/10.1186/1748-7188-7-13): original result and arbitrary-indegree question.
- [Willson (2013)](https://doi.org/10.1007/s11538-013-9872-z): tree-average reconstruction in restricted topological classes.
- [Xu and Ané (2023)](https://doi.org/10.1007/s00285-022-01847-8): average-distance identifiability with a different root and edge parameterization.
- [Bordewich, Huber, Moulton and Semple (2018)](https://doi.org/10.1007/s00285-018-1218-x): shortest distances, a distinct observable.

A literature search found no directly matching arbitrary-degree theorem with these hypotheses; this is not a proof of priority. Joint recovery without the stated rank or private-fork conditions, recovery of unobserved roots or unknown graphs, and unrestricted hybrid incoming lengths are not claimed. A weaker structural guarantee using fewer private forks remains open in this package.

The-Anh Vu-Le directed the task. OpenAI Codex developed the argument, source code, implementation, and research draft. Independent mathematical and biological review has not been obtained. No Palomar submission has been made.
