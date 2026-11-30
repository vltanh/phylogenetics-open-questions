# Ordinary vertices of symmetric tropical two-site medians

Research draft for **`lin2018.2`**, Question 28 of Lin–Yoshida, *Tropical Fermat–Weber Points* (2018).

## Result

For two observations, translate one to zero and normalize their difference to have minimum zero and maximum `L > 0`. Let `k` be the number of coordinates strictly between those extrema, counting multiplicities. The ambient Fermat–Weber polytope has at most

\[
k2^k+2
\]

**ordinary vertices**. Equality holds exactly when the middle levels are pairwise distinct and no two distinct levels sum to `L`. One midpoint level is allowed. The draft gives every vertex explicitly and a duplicate-free enumerator using `O(k log k + kV)` arithmetic operations for `k ≥ 1`, where `V` is the output size. The empty-middle case is a two-vertex interval handled in constant time. Coincident projective observations give a singleton.

The bound is attained by **two positive, fully resolved ultrametric trees on every `n ≥ 3` taxa**, with

\[
k=\binom n2-2,\qquad
u_{ij}=5^j,\qquad v_{ij}=4\cdot5^n\,5^{n-1-i}\quad(0\le i<j<n).
\]

Their integer coordinates use `O(n)` bits each. Consequently explicit ordinary-vertex output cannot have polynomial total running time in the input size, already for two binary trees. This is an output-size obstruction, not an NP-hardness result.

For every `r ≥ 1`, the `2r` trees `u, 2u, …, ru, v, 2v, …, rv` have **the same median polytope**. All observations are projectively distinct positive binary metrics, distributed across two caterpillar topologies. No duplicated observation is needed.

The median polytope is in the ambient tropical projective space. Its ordinary vertices need not be ultrametrics. Intersecting the polytope with tree space is a different problem.

## Prior work and remaining scope

- [Lin–Yoshida (2018)](https://doi.org/10.1137/16M1071122), Question 28, poses the symmetric-metric computation and vertex-listing question.
- [Comăneci–Joswig, *Tropical medians by transportation*](https://doi.org/10.1007/s10107-023-01996-8) already gives **asymmetric** Fermat–Weber cube examples with exponentially many ordinary vertices (Example 8). Exponential output for that setting is not new here.
- [Sabol–Barnhill–Yoshida–Miura (2026)](https://doi.org/10.1007/s00454-026-00864-4) provides strongly polynomial min-cost-flow and shortest-path computation of facet and **tropical-vertex** descriptions, including the symmetric metric. This is compatible with exponentially many ordinary vertices.

This draft adds the exact symmetric two-site classification, the sharp count and equality condition, and sharp binary-tree realizations for every even sample size. It does not claim an output-polynomial ordinary-vertex algorithm for arbitrary samples. Independent publication-level novelty review remains pending.

## Files

| Path | Purpose |
| --- | --- |
| `docs/paper.tex` | Complete draft paper, proofs, primary-source comparison and formal-scope table |
| `docs/paper.pdf` | Rendered draft, generated during integration |
| `lean/TwoSiteVertices/Metric.lean` | Actual symmetric distance, metric interval and box reduction |
| `lean/TwoSiteVertices/Extreme.lean` | Ordinary extreme-point certificates using Mathlib `Set.extremePoints` |
| `lean/TwoSiteVertices/Completeness.lean` | Necessity and complete finite vertex list |
| `lean/TwoSiteVertices/Counting.lean` | Sharp bound, exact equality criterion and midpoint count |
| `lean/TwoSiteVertices/PowerSums.lean` | Elementary integer separation lemmas |
| `lean/TwoSiteVertices/Caterpillars.lean` | Explicit binary ultrametrics and sharp phylogenetic count |
| `lean/TwoSiteVertices/EvenSamples.lean` | Distinct scaled observations with unchanged median set |
| `lean/palomar/TwoSiteVertices/` | Independent Challenge, matching Solution, comparator and v0.4 metadata |
| `checks/vertices.py` | Exact rational, output-sensitive ordinary-vertex generator |
| `checks/verify.py` | Independent active-basis and phylogenetic arithmetic checks |

## Validation status

**Lean compilation was not run.** These are complete source-reviewed proof drafts, not kernel-verified results. No Palomar comparator, NanoDa run, or strict axiom audit result is claimed. The independent challenge has 12 intentional proof holes; the proof library and matching Solution have no proof holes or added axiom declarations.

Completed checks:

- 40 exact comparisons against independent active-basis vertex enumeration, covering repeated, complementary and empty middle-coordinate patterns.
- 20 midpoint and separated-level count checks.
- Explicit caterpillar checks for 18 taxon sizes, `n = 3, …, 20`.
- 2,120 exact metric equalities for all generated vertices of the `n = 3, 4, 5` tree examples.
- 15 even-sample checks with 2, 4, 6, 8 and 10 distinct observations for those three taxon sizes.
- Textual equality of independent definitions and all 12 Challenge/Solution statements.
- Independent agent review of the core vertex geometry, explicit power construction, and even-sample extension.

Run the non-compilation checks from this directory:

```bash
python checks/verify.py
python lean/scripts/check_alignment.py
```

The project pins Lean and Mathlib to `v4.37.0-rc1`. The remaining validation gates, intentionally unrun here, are:

```bash
cd lean
lake build TwoSiteVertices Palomar
lake env lean scripts/Audit.lean
```

Then run the Palomar comparator using `palomar/TwoSiteVertices/comparator.json`, with NanoDa enabled. `permitted_axioms` contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Exact formal scope

The formalized normal form uses every original coordinate and includes repeated extrema. The extreme-point and counting theorems use the reduced coordinates after forced entries are removed. The elementary affine deletion/restoration identification, interpretation of strict positive caterpillar ultrametrics as rooted tree graphs, and arithmetic/bit-complexity accounting are explained in the paper rather than supplied as separate Lean equivalences or a formal cost semantics. The Python enumerator is independently checked; it is not extracted from Lean.

The theorem hypotheses contain only their stated geometric or arithmetic assumptions. In particular, the phylogenetic construction proves that its middle levels satisfy the sharpness criterion; that criterion is not assumed for the input trees.
