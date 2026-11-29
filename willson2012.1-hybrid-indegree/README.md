# Known inheritance identifies lengths at arbitrary hybrid degree

**Continuation candidate:** new source extends this package toward joint recovery of unknown inheritance and lengths using observable matrix certificates and exclusive private forks. The new Lean modules and three additional Palomar targets are **not yet kernel-verified**. See [the candidate argument](docs/unknown-inheritance-candidate.md) and [continuation status](checks/CONTINUATION.md). The accepted five-target baseline below remains verified at commit `0ab87c4`; its verification status does not apply to the new extension.

**Catalogue question:** `willson2012.1`. **Scope:** the specified-inheritance part of Willson's arbitrary-indegree question, plus a complete unknown-inheritance fiber calculation for a star scaffold.

## Result

On a supplied finite rooted normal network, **every arc length is identifiable from tree-average distances when the root is observed and all positive inheritance probabilities are supplied**. Hybrid indegrees, hybrid outdegrees, and the arrangement and number of hybrids are unrestricted. Incoming hybrid arcs have length zero; remaining lengths may be zero. Unobserved normal vertices must have at least two children.

The graph hypotheses are explicit: every nonroot vertex has a parent, every unobserved vertex has a child of indegree one, and distinct parents of the same vertex are incomparable by ancestry. Normal descendant witnesses are constructed from these hypotheses in Lean; their existence is not an extra assumption.

This extends the specified-inheritance portion of Willson's 2012 theorem beyond two-parent, one-child hybrids and permits nonuniform known probabilities. **It does not establish joint recovery of unknown inheritance probabilities and lengths on arbitrary networks.** The graph and root observation are supplied, and incoming hybrid lengths are fixed to zero.

[Draft paper](docs/paper.pdf) · [Paper source](docs/paper.tex) · [Main theorem](lean/HybridIndegree/Displayed.lean) · [Recovery algorithm](infer_lengths.py)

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

The independent Challenge imports only Mathlib and reproduces the exact shared definition block. Its five `sorry` placeholders are deliberate problem statements. The Solution imports the proof library and does not import the Challenge. The library and Solution contain no proof placeholders. The audit rejects every axiom except `propext`, `Quot.sound`, and `Classical.choice`.

| Paper content | Lean declaration |
| --- | --- |
| Explicit independent-parent expectation | `treeExpectation`, `expectation_kernel`, `treeAverageDistance_eq` |
| Normal witnesses exist | `NormalNetwork.exists_normal_witness` |
| Hybrid witness identity and inverse | `NormalNetwork.hybrid_witness_identity`, `hybrid_parent_recovery` |
| All-degree identifiability | `normal_network_tree_average_identifiable` |
| Complete star fibers | `StarParameters.observe_eq_iff`, `fiber_reweight`, `observe_reweight` |
| Exact positive domain of each fiber | `StarParameters.positive_reweight_iff` |

**Verification status (accepted five-target baseline):** all verification gates passed on 29 November 2026 for source commit `0ab87c4033f4aa7d477e52c4dced5317f3f02c90`. The full Lean library, independent Solution, and standalone Challenge compile with the pinned toolchain. The audit checks 238 declarations, including the five Palomar targets, and permits only `propext`, `Classical.choice`, and `Quot.sound`; its output is recorded in [checks/lean-axioms.txt](checks/lean-axioms.txt). Shared-definition parity and exact-rational implementation checks pass (29 tested indegrees, one interacting network, and an unknown-inheritance collision). Palomar's independent comparator accepts all five statements and proofs after rebuilding from a fresh project copy with the normal sandbox; both Nanoda and Lean's default kernel accept the Solution. The PDF builds and has been visually reviewed. See [checks/VERIFICATION.md](checks/VERIFICATION.md) for the immutable CI evidence and reproduction commands. No submission has been made.

## Sources and remaining work

- [Willson (2012), Theorem 4.1 and Section 6](https://doi.org/10.1186/1748-7188-7-13): original result and arbitrary-indegree question.
- [Willson (2013)](https://doi.org/10.1007/s11538-013-9872-z): tree-average reconstruction in restricted topological classes.
- [Xu and Ané (2023)](https://doi.org/10.1007/s00285-022-01847-8): average-distance identifiability with a different root and edge parameterization.
- [Bordewich, Huber, Moulton and Semple (2018)](https://doi.org/10.1007/s00285-018-1218-x): shortest distances, a distinct observable.

A literature search found no directly matching arbitrary-degree, specified-inheritance theorem; this is not a proof of priority. General recovery with unknown inheritance, unobserved roots, unknown graphs, or unrestricted hybrid incoming lengths is not claimed. Willson's side-witness setting for unknown inheritance remains a natural next target.

The-Anh Vu-Le directed the task. OpenAI Codex developed the argument, source code, implementation, and research draft. Independent mathematical and biological review has not been obtained. No Palomar submission has been made.
