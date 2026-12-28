# A conic formulation and vertex-cover reduction for BHV Fréchet means

**Question:** `owen2011-fast.1`, Owen–Provan (2011), *A fast algorithm for computing geodesic distances in tree space*, Section 5. [Original paper](https://doi.org/10.1109/TCBB.2010.3).

**Result:** weighted BHV mean computation reduces to at most `2^k` polynomial-size second-order cone programs, where `k` is the size of any vertex cover of the input-split incompatibility graph. Each program optimizes over a closed orthant, including zero-length boundary edges. Feasible conic variables produce a genuine finite compatible tree path and a checkable objective upper bound.

The pinned Lake build and axiom audit passed. The audit checked 323 project
declarations. Lean and NanoDa accepted all 14 targets in Comparator replay.
Numerical comparisons and exact rational certificate replay passed. The
manuscript records the earlier source review. Palomar submission is pending.

## Main construction

For variable candidate lengths `a_i` and fixed datum lengths `b_j`, require nonnegative overheads `v_i,w_j` satisfying `v_i w_j ≥ a_i² b_j²` on incompatible pairs. The squared-distance epigraph minimizes the Euclidean squared baseline plus `Σv+Σw`. Each constraint is the Lorentz cone `‖(2b_j a_i,v_i−w_j)‖₂ ≤ v_i+w_j`, with rational coefficients for rational input.

The upper-certificate proof deletes left edges by `τ_i=a_i²/(a_i²+v_i)` and grows right edges after `σ_j=w_j/(b_j²+w_j)`. The cone inequality implies `τ_i≤σ_j` on incompatible pairs. Sorting all switch times gives a finite compatible-orthant path; its energy bounds squared distance. Zero candidate coordinates are handled explicitly, including the `0/0` scheduling case.

For the converse, a classical Owen–Provan geodesic support provides attaining overheads `v_i=(B_h/A_h)a_i²` and `w_j=(A_h/B_h)b_j²`. **Existence/completeness of those classical supports is cited background.** The formal epigraph theorem explicitly takes that witness and its published distance formula. The conversion and exact cost are proved; the new conic-to-metric direction assumes no support formula or proposed distance inequality.

For the global search, delete splits absent from every input tree using a proved contraction. Given a cover `K`, enumerate compatible `A⊆K`, then add every uncovered split compatible with `A`. These at most `2^k` completions cover every possible input-supported tree. The no-new-splits fact predates this package; the conic formulation and parameter-controlled reduction are its proposed contribution.

## Deliverables and alignment

- [Paper PDF](docs/paper.pdf) and [LaTeX](docs/paper.tex).
- [Lean library](lean/CentroidSOCP): finite paths, grids, zero-safe schedules, support conversion, projection, and cover reduction.
- [Palomar package](lean/palomar/CentroidSOCP): independent Challenge/Solution, comparator, metadata, 14 targets.
- [Optimizer and replay](checks/mean_socp.py), [independent checks](checks/check_mean_socp.py), and [recorded results](checks/results.json).

| Paper | Lean declarations in `CentroidSOCP` |
|---|---|
| Theorem 1 | `cone_upper_bound` |
| Theorem 2(a–b) | `proper_support_cone`, `epigraph_from_geodesic_support` |
| Theorem 3(a–b) | `restriction_contraction`, `frechet_restriction` |
| Theorem 4(a–d) | `candidate_sound`, `candidate_covers`, `candidate_count`, `global_from_candidates` |
| Lemma 5(a–c) | `cone_time_order`, `trim_zero_rows`, `rotated_cone_iff` |
| Lemma 6(a–b) | `grid_exists`, `timed_upper_bound` |

## Reproduce

From this directory:

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/verify.py
python3 checks/mean_socp.py checks/example.json > /tmp/bhv-mean.json
python3 checks/mean_socp.py checks/example.json --check /tmp/bhv-mean.json
```

Replay uses only the standard library. Source checks compare all 14 library/Challenge/Solution signatures, literal definitions, import isolation, and absence of holes or extra axioms. They do not run Lean.

The recorded run covers 1,100 graphs on at most five vertices, 60 fixed-point SOCP values against exhaustive proper-support distances, 12 weighted product-of-star means against analytic formulas, and eight global means against independent all-orthant numerical optimization. Largest differences were approximately `6.06e-8` for squared distance and `5.17e-8` for mean objective. Tests also cover zero candidate lengths, empty trees, rational-string inputs and weights, common-topology means, and altered certificates.

One solve reported possible numerical inaccuracy. Rounded overheads were repaired to rational feasibility and all upper certificates replayed exactly. **These upper certificates do not certify the solver's global optimization gap.** Finite tests do not establish the universal theorem or large-data performance; the implementation is not extracted from Lean.

The supplied example has cover size `3`, six maximal candidate orthants, and analytic optimum `76/3`. Its mean has rooted clusters `ab` and `df` of lengths `2/3` and `4/3`.

Reproduce the Lean checks with the following commands.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CentroidSOCP/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`; the manifest follows the Fischer reference layout. Only Challenge has intentional `sorry` placeholders. Solution never imports Challenge. Palomar project path: `owen2011-fast.1-orthant-socp-centroids/lean`.

## Scope and remaining work

Bačák (2014), Miller–Owen–Provan (2015), and Skwerer–Provan–Marron (2018) already gave mean algorithms and fixed-orthant optimization methods. This package provides an exact conic reduction. It does not settle unparameterized exact complexity, promise finite-precision exact optimal lengths, or establish superiority over those methods. It does not address the unsquared geometric median.

Practical cover sizes, certified global numerical gaps, large-data benchmarks, and independent novelty review remain open. Formalizing classical geodesic-support completeness would remove the remaining background witness boundary.

## Credits

The-Anh Vu-Le directed the project. OpenAI agents developed the proofs, Lean draft, manuscript, prototype, and independent checks; another geometry agent reviewed the core mathematics. The orthant-chain setup adapts the earlier unmerged Amenta certificate draft, with definitions copied into this self-contained package. No independent human review or original-author endorsement is claimed. Apache-2.0, following the repository license.
