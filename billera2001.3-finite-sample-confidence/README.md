# Finite-sample confidence regions for multipartite BHV means

**Catalogue:** `billera2001.3` (Billera–Holmes–Vogtmann, 2001).  
**Status:** **Partial**.  
**Research claim:** exact nonasymptotic confidence regions and topology certificates on a prescribed complete-multipartite conflict class.  
**Formal status:** source-reviewed, uncompiled Lean draft; no kernel check or Palomar submission.

For an *a priori* known universe of possible rooted clades, whose incompatibility graph is a disjoint union of complete multipartite components, the empirical Fréchet mean can be computed algebraically, and its population counterpart has an explicit distribution-free confidence region, even at sticky topology boundaries.

For independent identically distributed trees and **known deterministic population radial bounds** `R_j` for each component, the procedure returns rational `epsilon_j` and an exact squared radius `C=4 sum_j epsilon_j^2` such that

`P(d_BHV(empirical_mean, population_mean)^2 <= C) >= 1 - delta`.

Strict margin tests certify the population topology page, collapsed origin, and positive individual splits. Every confidence threshold is computed from `Fraction`, integer square roots and a dyadic union bound. A symbolic radical engine is used for multidimensional page comparisons; any unproved sign is withheld rather than guessed from floating-point values. The implementation does **not** assert polynomial bit complexity for arbitrary radical comparisons.

## Reproduce

Requires Python 3 and SymPy for the multipartite exact-algebraic implementation:

```bash
python -m pip install -r checks/requirements.txt
python checks/confidence.py --demo
python checks/confidence.py < checks/demo.json
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/package_check.py
```

Input fields are `taxa`, `allowed_clades`, `known_population_radial_bounds`, `failure_probability`, and an array `trees` with per-tree positive `splits`/`clade`/`length` entries. The **allowed-clade universe and caps must be specified before seeing samples** and must cover the *entire population support*; observing no forbidden clade in the supplied sample does not prove this condition. Any known radius cap violation detected in the observations is rejected.

The implementation uses rooted clades. The unrooted BHV formulation can be handled via an outgroup, as explained in the paper. It accepts zero-length edges and multifurcations in the BHV completion.

## Key outputs

- Exact empirical mean topology and algebraic branch lengths.
- Rational confidence radius **squared**, with guaranteed coverage under the specified population model.
- Componentwise page margin descriptors and high-confidence population topology certificates.
- A CLI cap/model validity check and a distinct negative theorem showing why an *unbounded-support* finite-radius guarantee is impossible.

## Deliverables

- [`docs/paper.pdf`](docs/paper.pdf), [`docs/paper.tex`](docs/paper.tex): six-page manuscript with complete proof and prior-work citations.
- [`PRIOR_WORK.md`](PRIOR_WORK.md): repository and literature audit.
- [`PROOF_MAP.md`](PROOF_MAP.md): exact manuscript-to-Lean mapping and conditional formal boundaries.
- `lean/BHVConfidence/`: five Lean modules with **22** theorem targets.
- `lean/palomar/BHVConfidence/Challenge.lean` and `Solution.lean`: independent definitions and replay; Comparator and v0.4 metadata included.
- `checks/verify.py`: exact combinatorial, probability, and signed-margin tests.
- `submission.zip`, `MANIFEST.sha256`, `submission.zip.sha256`: deterministic source/PDF Palomar handoff.

Existing work in Willis (2019), Brunel–Serres (2024), Anaya et al. (2020), Lammers et al. (2023), and the companion repo [PR #472](https://github.com/vltanh/phylogenetics-open-questions/pull/472) is credited explicitly. In particular, the general CAT(0) concentration inequality, the historical BHV confidence-set construction, and the multipartite mean formula are **not** claimed as new discoveries here.

## Verification boundary

The code tests and source alignment pass; the PDF was rendered and visually checked. Canonical Lean modules and the independent Solution contain no intentional `sorry`, `admit` or new axioms; the Challenge has exactly its 22 intentional targets. **No Lean compilation, elaboration, kernel checking, executable axiom audit, Comparator/NanoDa, or external Palomar submission occurred.** The paper's geodesic gluing/product geometry, proximal map argument, stochastic construction, and cited concentration inequalities are mathematical inputs, not an end-to-end Lean tree-space formalization. This is a research draft pending human specialist and priority review.
