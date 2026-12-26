# Quartet signal after full gene-tree length thresholding

**Question:** `springer2020.1` (2020), Direct sequence-based inference.

**Status: Partial.** The new mathematical results below are claimed within a precise oracle observation model. Lean proof scripts are source-reviewed, uncompiled drafts.

## Results

For the MSC with one sampled lineage per species, the full-tree results allow each species population to have its own finite positive pairwise coalescent rate and finite positive additive metric rate, shared by all lineages occupying that population. The root population lasts indefinitely. The explicit four-taxon integral formulas use common coalescent units.

1. **For any finite number of taxa, collapse each true full gene-tree edge shorter than any fixed finite threshold. The retained correct quartet remains strictly more probable than either retained alternative.** Thresholding occurs before quartet restriction.
2. More generally, the joint law of the correct quartet and the multiset of full internal-path edge lengths dominates either incorrect topology on every measurable set. A carrier-permutation coupling proves this; auxiliary descendant decorations and late arrivals are permitted. Any common nonnegative function of that multiset preserves weak ordering. This is an unnormalized comparison, not conditional stochastic dominance.
3. Explicit four-taxon integrals and positive witnesses give a separate proof for weights of the summed internal length. Independently collapsing each edge with probability `exp(−λℓ)` commutes with restriction. The exact criterion is `c(0)=1` and `c(x+y)=c(x)c(y)`.
4. Strict quartet ordering gives oracle statistical consistency of the exact maximum-quartet-score estimator, including the full-gene-tree anomaly zone. Under hard full-edge thresholds and exponential retention, union-of-input-splits candidate sets contain the true tree eventually almost surely. No heuristic optimization guarantee is claimed.

A hard full-tree threshold does not commute with restriction, yet is consistent under this model. Projectivity is therefore sufficient for the older four-taxon reduction, not necessary for consistency. Bootstrap/aLRT thresholds on finite-sequence estimated gene trees, gene-tree inference errors, and inherited lineage-specific rate effects remain open here. Population-specific rate variation is covered; rate multipliers attached to particular lineages are not assumed exchangeable.

## Prior work and novelty boundary

Springer et al. ask about collapse consistency. Molloy, Gatesy and Springer (2022) already settle the specified neutral retroelement model. Weighted ASTRAL (Zhang and Mirarab, 2022) already defines the support-path formula `1 − product(1 − support)` and studies an MSC-plus-error support model. We do not claim these constructions or consistency results as new.

The main contribution offered for review is the full-path joint-measure dominance theorem and the arbitrary-taxon hard full-edge threshold consequence. The explicit four-taxon integrals and projectivity criterion remain supporting results. The new score counts a surviving quartet once per locus; insertion counts and multiple single-bipartition observations are different scores. See `docs/SEARCH.md` for the repository and literature audit.

## Contents

- `docs/paper.tex`, `docs/paper.pdf`: draft with coalescent-history proofs, carrier coupling, and the formal boundary.
- `lean/ProjectiveCollapse/`: actual 18-history enumeration, exponential integrals, finite full-genealogy carrier invariances, path identities, and score comparison.
- `lean/palomar/ProjectiveCollapse/`: standalone Challenge, matching Solution, v0.4 metadata, and strict Comparator configuration.
- `checks/quartet_weights.py`: reference program for full-edge thresholds, quartet-first thresholds, and expected Poisson-collapse weights on a supplied weighted tree.
- `checks/verify.py`: exact genealogy/contraction checks and independent numerical history integrals.
- `checks/carrier_histories.py`: 4,860 exact full-genealogy histories, unequal carrier decorations, late focal/auxiliary arrivals, and five long-edge witnesses; uses independent explicit graph cuts.
- `submission.zip`, `MANIFEST.sha256`, `submission.zip.sha256`: deterministic review/submission bundle.

## Reproduce

```sh
python3 checks/verify.py
python3 checks/carrier_histories.py
python3 checks/quartet_weights.py checks/example.json --mode full-threshold --parameter 1
python3 checks/quartet_weights.py checks/example.json --mode poisson --parameter 1
python3 lean/scripts/sync_submission.py --check
python3 checks/check_package.py
python3 checks/package.py
```

The numerical checker uses SciPy. The reference weighting program uses only the Python standard library. It does not infer gene trees, estimate support, or optimize a species tree.

## Verification boundary

No Lean compilation, elaboration, kernel acceptance, runtime axiom audit, Comparator or NanoDa execution is claimed. All proof-library/Solution sources are admission-free on static inspection; the Challenge contains the intentional targets.

The formal statements cover the explicit four-lineage integrals, finite carrier-tree equivariance, singleton decoration and independently address-dependent attachment-length invariance, and path/profile results. The general n-lineage MSC probability construction, the conditional measure-preserving carrier coupling, its strict positive-history event, the law of large numbers, binary-tree reconstruction, and eventual candidate membership remain paper-level proofs/background. The new arbitrary-n probabilistic theorem is not claimed as fully formalized. No desired score ordering is assumed in the finite-tree or four-taxon proofs.
