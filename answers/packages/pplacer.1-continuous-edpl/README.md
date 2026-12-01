# Continuous EDPL with exact within-edge uncertainty

**Question:** [`pplacer.1`](https://doi.org/10.1186/1471-2105-11-538), Matsen, Kodner and Armbrust (2010), the extension after Methods Eq. (4).

**Scope:** exact continuous expected distance between placement locations for arbitrary finite mixtures of uniform edge segments and vertex atoms, on reference trees of arbitrary finite size and shape. Subdivide edges at density breakpoints and atom locations. This is a partial answer to the broader research direction: it assumes the posterior histogram is supplied and does not certify approximating an arbitrary model-derived density by that histogram.

**Verification:** [CI passed](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46271054693/job/141371827609): the complete Lean library and Solution, the enforcing 137-declaration axiom audit, 510 exact rational checks, statement alignment, and the sandboxed Palomar comparator with both Lean and NanoDa. See [the verification record](VERIFICATION.md) for exact versions and evidence.

The source paper already integrates attachment position and pendant branch length for its edge marginal likelihood (Eq. 1). The remaining suggestion concerns integrating positions in the **uncertainty statistic** instead of assigning all edge mass to one representative. This package addresses that suggestion.

## Result

For elementary edge `e`, let `ℓ_e` be its length, `m_e` its uniform posterior mass, and `b_e` the posterior mass beyond its distal endpoint, including a distal-endpoint atom. Then the unnormalized expected pairwise distance is

\[
D=\sum_e\ell_e\left[2b_e(1-b_e)+m_e(1-2b_e)-\frac23m_e^2\right].
\]

Normalized EDPL is `D/L`, where `L>0` is total reference-tree length. Replacing every uniform segment by its midpoint loses exactly

\[
D-D_{\rm mid}=\frac13\sum_e\ell_em_e^2.
\]

If all elementary lengths are at most `h`, this loss lies in `[0,h/3]`; the normalized loss is at most `h/(3L)`. Unit uniform mass on one length-`h` edge attains the bound. A representative point would report zero uncertainty in this example; continuous EDPL reports `h/3` before normalization.

This correction is for **midpoints of uniform segments**, not arbitrary maximum-likelihood locations. No empirical improvement in sequence placement accuracy is claimed.

## Proof and exact scope

[Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Lean definitions](lean/ContinuousEDPL/Defs.lean) · [Lean main results](lean/ContinuousEDPL/Main.lean)

The Lean quantity is a literal finite weighted sum of real double integrals of the distance, not a formal symbol whose evaluation is assumed. The geometric model is explicit edge-cut coordinates:

- a component wholly proximal to a cut has coordinate `0`;
- a component wholly distal has coordinate `1`;
- a component uniform on the cut edge has coordinate `u`, integrated over `[0,1]`.

Distance is the sum over cuts of edge length times absolute coordinate difference. This is the standard representation of tree path distance. The formal development uses this representation as its input and does not formalize a separate graph parser or a likelihood calculation. Its identities actually hold for any finite arrays of those three coordinate types. For the `h/3` bound, the hypothesis that total uniform mass across cuts is at most one records the fact that each tree component varies on at most one elementary edge.

The elementary proof integrates `|u-v|` by splitting at `u`, obtaining `1/3` after the second integration. The eight endpoint/uniform cases are equally explicit. Finite sum factorization then gives both formulas.

| Paper result | Lean declaration |
| --- | --- |
| One-coordinate integral | `pairIntegral_formula` |
| Exact cut formula | `expectedDistance_formula` |
| Exact midpoint correction | `midpoint_correction` |
| Nonnegative feasible contribution | `contribution_nonnegative` |
| Sharp unnormalized error bound | `midpoint_error_bound` |
| Normalized error bound | `normalized_error_bound` |
| Attainment by one uniform segment | `single_segment_exact` |

## Practical calculation

`checks/continuous_edpl.py` is a dependency-free rational-arithmetic prototype. It takes a rooted tree, edge lengths, uniform edge masses, and vertex atom masses. A postorder pass accumulates distal masses and evaluates the formula using a linear number of arithmetic operations. Rational bit complexity depends on the inputs. The implementation and its traversal are not formally verified.

```sh
python3 checks/continuous_edpl.py           # exact single-edge example
python3 checks/continuous_edpl.py input.json
python3 checks/verify.py
```

JSON fields are `parent`, `length`, `uniform_mass`, and `atom_mass`. Vertex `0` is the root (`parent[0]=null`), and each parent precedes its children. Entries of `length` and `uniform_mass` at vertex `v>0` describe its incoming edge. Root entries are zero. Masses must be nonnegative and sum to one; values may be integer, decimal, or fraction strings.

The independent test computes actual path distances on midpoint-subdivided trees and compares the resulting quadratic pairwise oracle with the postorder implementation on 510 exact rational cases. It covers arbitrary branching, adjacent segments, atoms, zero-length edges, and the sharp single-edge case.

## Reproduce and Palomar

Lean and Mathlib: **v4.37.0-rc1**.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge.py --check
lake env lake comparator --config=palomar/ContinuousEDPL/comparator.json
```

The Palomar project path is `pplacer.1-continuous-edpl/lean`. The challenge copies the definitions independently and contains only intentional statement placeholders. The solution imports the proved library and restates the challenge statements. No placeholder is permitted in the library or solution. The comparator configuration permits only `propext`, `Quot.sound`, and `Classical.choice`.

The comparator requires Linux bubblewrap and a compatible `nanoda_bin` on `PATH`. The [CI workflow](https://github.com/vltanh/phylogenetics-open-questions/blob/2b251263fd852bebe337fac1150d232635b4c5f3/.github/workflows/placement-theory.yml) builds NanoDa 0.4.31 at commit `8de7e0c4ed3052745a7f8725164efd9e76d84c56`, the revision pinned by Lean v4.37.0-rc1, using Rust 1.90.0 and its checked-in lockfile. The Palomar package is ready for submission; no submission has been made.

## Prior work and limits

Expected pairwise dissimilarity is classical (Rao, 1982). Evans and Matsen (2012) already treat spread placements as probability distributions and develop computable tree-integral methods. This package claims neither the original probability-measure framework nor a new general tree-distance identity. It gives explicit continuous-EDPL evaluation, an exact midpoint correction, and their formal verification for a stated representation.

What remains: derive or sample model-based within-edge posterior densities; certify histogram approximation error for those densities; integrate the method into placement software; measure cost and calibration on biological data. A `.jplace` record with only edge weights and representative coordinates does not determine the missing within-edge distribution.

OpenAI Codex prepared this draft, proof, code, and package at the maintainer's request. No independent human review is claimed.
