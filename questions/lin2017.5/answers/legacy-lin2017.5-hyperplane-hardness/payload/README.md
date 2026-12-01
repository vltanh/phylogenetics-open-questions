# Hitting Set inside sum-distance tropical hyperplane regression

**Result status: Partial.** General arbitrary-data hardness is established; fixed-rank and ultrametric-only regression remain open.

**Question:** `lin2017.5`, Lin–Sturmfels–Tang–Yoshida (2017), *Convexity in Tree Spaces*, Section 6. [Original paper](https://doi.org/10.1137/16M1079841).

**Result:** an explicit approximation-preserving Hitting Set reduction to the original **sum of tropical distances** objective. The minimum fitting loss is exactly the minimum hitting-set size. This establishes a complexity barrier for general Dressian/Grassmannian regression, already for finite tropical hyperplanes, which also admit an explicit Stiefel realization.

**Verification status:** mathematically reviewed within the agent team; complete Lean proof scripts are **source-reviewed and uncompiled**. No successful elaboration, kernel check, executable axiom audit, Comparator/NanoDa run, human review, or Palomar submission is claimed. The package is prepared for submission review.

## Main theorem

Let `V` have `n ≥ 1` vertices, and let `H` be any finite family of nonempty subsets of `V`. There are `n + |H|` unweighted observations in `R^(n+1)/R1`, with every coordinate in

`{−(n+1), −1, 0}`.

For an apex normalized to `a_0 = 0`, the residual is the second-smallest entry of `a−u` minus its smallest entry. Write `L_H(x)` for the sum of these residuals over the constructed observations.

- Every hitting set `C` gives the binary apex `x_i = 0` on `C`, `1` elsewhere, with **`L_H(x) = |C|`**.
- Every real apex, including a nonoptimal one, yields a hitting set with **`|C| ≤ L_H(x)`**.
- Therefore **`min_x L_H(x) = τ(H)`**, the minimum hitting-set cardinality, and the minimum is attained.
- Decision thresholds and approximation factors are preserved exactly. The extraction procedure is polynomial on rational apices and uses exact arithmetic.

The graph case is Minimum Vertex Cover. In particular the fitting problem is strongly NP-hard, and even the graph subclass excludes a PTAS unless `P = NP`, using the published APX-hardness of degree-three Vertex Cover. The complete hypergraph reduction also transfers Set Cover approximation barriers; the paper carefully keeps the Set Cover universe-size parameter separate from the ambient dimension and total sample size.

## Why the finite construction works

Set `M = n+1`. The observation for vertex `i` has anchor coordinate `−1`, coordinate `i` equal to `0`, and all other coordinates `−M`. The observation for a nonempty set `S` has anchor and `S` coordinates `0`, and all others `−M`.

If a candidate has loss at most `n`, its smallest vertex coordinate is at least `1−n`. This forces every suppressed score to be at least `2`. Clipping each coordinate to `[0,1]` therefore yields the lower-cost objective

`F_H(z) = Σ_i (1−z_i) + Σ_(S∈H) min_(i∈S) z_i`.

This function is concave. Round one coordinate at a time to a cheaper endpoint. For the resulting binary vector, the objective is the number of selected vertices plus the number of unhit sets. Add one vertex from each unhit set. If the initial loss exceeds `n`, selecting all vertices already satisfies the extraction bound.

A uniform small suppression constant is unsafe: an isolated vertex plus a five-vertex clique has a false loss-2 fit when `M=1`, although its minimum cover has size 4. The finite localization lemma is essential.

## Priority, exclusions, and literature audit

This problem was selected after excluding work already represented in existing PRs: unique tropical medians (`lin2018.1`), median-polytope vertices (`lin2018.2`), Stiefel containment (`yoshida2019.1`), symmetric tropical consensus (`comaneci2024.1`), and PCA median containment (`page2020.1`).

The first candidate, **`lin2017.4`**, was dropped after a source check showed that its basic constrained-centroid route is already available:

- Comăneci, [*Tropical convexity in location problems*](https://doi.org/10.1007/s00186-024-00869-w), Theorem 18, provides the relevant tropical-hull existence/projection framework. Its discussion of locating hyperplanes also covers the sum-distance objective but does not supply this hardness reduction.
- Cox–Sabol–Talbut–Yoshida, [*Tropical Fermat–Weber Points over Spaces of M-Ultrametrics*](https://doi.org/10.1007/s10013-026-00799-6), [Theorem 12 in the preprint](https://arxiv.org/html/2505.09584v3), identifies the constrained Fermat–Weber set as the projection of the ambient set. It is credited rather than presented as new centroid work.

The principal nearby regression result is Akian–Gaubert–Qi–Saadi, [*Tropical Linear Regression and Mean Payoff Games*](https://doi.org/10.1137/21M1428297). It concerns **maximum error**, whereas this package concerns **sum error**. Known mixed-integer formulations do not themselves prove NP-hardness. Primary-source searches for tropical hyperplane/Hitting Set/Vertex Cover reductions did not locate this construction; independent novelty review remains pending.

Background hardness sources: [Alimonti–Kann (2000)](https://doi.org/10.1016/S0304-3975(98)00158-3), Theorem 3.1, and [Dinur–Steurer (2014)](https://doi.org/10.1145/2591796.2591884), Section 6.2. Their complexity theorems are cited, not re-formalized.

## Exact formal coverage

All definitions describe actual finite data rows and arbitrary real apices. No target assumes the desired localization, rounding result, or a pre-restricted cube.

| Manuscript item | Lean target |
|---|---|
| Finite residual and ordered-score identity | `gap_two_smallest` |
| Finite suppression/localization | `localization` |
| Clipping lower bound | `reduced_le_loss` |
| Actual loss throughout the cube | `cube_loss_eq_reduced` |
| Finite concave rounding | `binary_rounding` |
| Repair to a hitting set | `repair_binary` |
| Full arbitrary-apex extraction | `extract_hitting_set` |
| Converse binary witness | `hitting_set_witness` |
| Every real decision threshold | `threshold_equivalence` |
| Exact attained optimum | `optimum_equality` |
| Exact approximation-factor implication | `approximation_transfer` |
| Equal-row Stiefel circuit algebra | `identical_row_circuit` |

The metric-distance/gap equivalence, general tropical Grassmannian/Stiefel background, classical Hitting Set complexity, and elementary bit/operation accounting are explicitly identified as background or mathematical consequences outside the Lean statements. The equal-row target proves the displayed circuit sum identity; it does not formalize tropical determinants. The paper and Lean use the same reduction and rounding proof.

## Files and reproduction

- `docs/paper.tex`, `docs/paper.pdf`: draft manuscript.
- `lean/HyperplaneHardness/`: definitions and proof scripts.
- `lean/palomar/HyperplaneHardness/`: independent Challenge, matching Solution, Comparator configuration, v0.4 metadata.
- `lean/scripts/sync_submission.py`: regenerates literal target signatures and independent copied definitions.
- `lean/scripts/Audit.lean`: future executable axiom report.
- `checks/verify.py`: exact-rational full-row checks and extraction implementation.
- `checks/source_audit.py`: literal declaration correspondence and source-hole scan.

Run the checks from this directory:

```bash
python checks/verify.py
python checks/source_audit.py
```

Recorded exact checks passed:

| Check | Count |
|---|---:|
| Graphs, all through five vertices | 1,099 |
| Full binary graph row evaluations | 33,866 |
| Rational graph candidate decodings | 25,277 |
| Hypergraph families, exhaustive through three vertices plus sampled larger families | 378 |
| Full binary hypergraph row evaluations | 10,020 |
| Rational hypergraph candidate decodings | 9,072 |
| Literal independent Challenge/Solution targets | 12 |

Future Lean checks, deliberately not run for this draft:

```bash
cd lean
lake update
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/HyperplaneHardness/comparator.json
```

The last command requires the Comparator tool and its sandbox dependencies to be installed. The manifest pins the same Lean/Mathlib release as the requested reference layout. Intentional proof placeholders occur only in the independent Challenge.

## What remains open

The result covers arbitrary finite tropical observations and a rank that grows with the dimension. It does not establish hardness or an exact algorithm for fixed rank, ultrametric-only samples, a prescribed phylogenetic ambient space, or statistically motivated restricted data. It also does not rule out useful practical heuristics. These restrictions are the next mathematical questions; full compilation and independent human/novelty review are the next verification gates.

AI agents drafted the proof, Lean sources, manuscript, and checks, with a separate coordinating-agent mathematical/source review. The maintainer has not been represented as having reviewed or endorsed the proof line by line.

## Submission bundle

[palomar-submission.zip](palomar-submission.zip) contains this question's paper, Lean project, metadata, and checks. [SUBMISSION.md](SUBMISSION.md) specifies the project path, review status, and verification commands. [MANIFEST.sha256](MANIFEST.sha256) covers the source files; [palomar-submission.zip.sha256](palomar-submission.zip.sha256) covers the archive.
