# Quartet signal under length censoring and projective gene-tree collapse

**Question:** `springer2020.1` (2020), Direct sequence-based inference.

**Status: Partial.** The new mathematical results below are claimed within a precise oracle observation model. Lean proof scripts are source-reviewed, uncompiled drafts.

## Results

For the MSC with one sampled lineage per species, common constant population size, and gene lengths in common coalescent units:

1. The joint law of the correct quartet and its internal length dominates either incorrect topology on every measurable length set. The comparison is unnormalized; it is not conditional stochastic dominance.
2. Every common nonnegative length weight preserves weak quartet ordering. A bounded weight bounded away from zero on some tail preserves strict ordering. This covers every finite threshold applied **after quartet restriction**, and `1 − exp(−λL)` for every `λ > 0`.
3. Independently collapsing each edge with probability `exp(−λℓ)` commutes with restriction on any number of taxa. The induced quartet survives with probability `1 − exp(−λΣℓ)`. The exact finite-path criterion for an independent local rule is `c(0)=1` and `c(x+y)=c(x)c(y)`.
4. Strict quartet ordering gives the correct expected maximum-quartet-score tree. Standard MSC restriction consistency and the law of large numbers give oracle statistical consistency, including the full-gene-tree anomaly zone. Exact constrained optimization is covered once the true tree is a candidate; under exponential collapse, union-of-input-splits candidate sets contain it eventually almost surely.

A deterministic full-tree edge threshold need not commute with restriction. We give a path-subdivision counterexample, **not an inconsistency counterexample**. Bootstrap/aLRT thresholds on estimated gene trees, gene-tree inference errors, and varying population-size/rate models remain open here.

## Prior work and novelty boundary

Springer et al. ask about collapse consistency. Molloy, Gatesy and Springer (2022) already settle the specified neutral retroelement model. Weighted ASTRAL (Zhang and Mirarab, 2022) already defines the support-path formula `1 − product(1 − support)` and studies an MSC-plus-error support model. We do not claim these constructions or consistency results as new.

The contribution offered for review is the explicit joint length/topology dominance theorem, its threshold consequence, and the restriction-compatible full-tree observation class. The new result counts a surviving quartet once per locus; insertion counts and multiple single-bipartition observations are different scores. See `docs/SEARCH.md` for the repository and literature audit.

## Contents

- `docs/paper.tex`, `docs/paper.pdf`: six-page draft with coalescent-history proofs and the formal boundary.
- `lean/ProjectiveCollapse/`: actual 18-history genealogy enumeration, Mathlib exponential-law integrals, positivity witnesses, finite bounds, path identities, and score comparison.
- `lean/palomar/ProjectiveCollapse/`: standalone Challenge, matching Solution, v0.4 metadata, and strict Comparator configuration.
- `checks/quartet_weights.py`: reference program for quartet-first thresholds and expected Poisson-collapse weights on a supplied weighted tree.
- `checks/verify.py`: exact genealogy/contraction checks and independent numerical history integrals.
- `submission.zip`, `MANIFEST.sha256`, `submission.zip.sha256`: deterministic review/submission bundle.

## Reproduce

```sh
python3 checks/verify.py
python3 checks/quartet_weights.py checks/example.json --mode poisson --parameter 1
python3 lean/scripts/sync_submission.py --check
python3 checks/check_package.py
python3 checks/package.py
```

The numerical checker uses SciPy. The reference weighting program uses only the Python standard library. It does not infer gene trees, estimate support, or optimize a species tree.

## Verification boundary

No Lean compilation, elaboration, kernel acceptance, runtime axiom audit, Comparator or NanoDa execution is claimed. All proof-library/Solution sources are admission-free on static inspection; the Challenge contains the intentional targets.

The formal statements cover the explicit four-lineage history-integral model and deterministic path/profile results. The construction of the full n-lineage MSC process, its sampling-consistency theorem, the law of large numbers, binary-tree reconstruction from quartets, and eventual candidate membership are stated background bridges in the paper rather than separately formalized probability/graph libraries. The coalescent score dominance itself is not assumed as a premise.
