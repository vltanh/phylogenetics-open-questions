# Quartet inference after length and bootstrap collapse

**Partial answer to springer2020.1.** Under the multispecies coalescent, thresholding true full gene-tree edges at any fixed finite length preserves the strict correct-quartet advantage. With Jukes–Cantor sites and the four-point estimator, an explicit sufficient fixed sequence length ensures consistency of exact maximum-quartet inference after collapse by nonparametric bootstrap support at any fixed cutoff below one. The result permits population-specific rates shared by lineages and full-tree anomaly zones.

The bootstrap result is for conditional iid sites and exact quartet optimization with the specified distance estimator. It does not establish the same guarantee for arbitrary sequence lengths, aLRT support or heuristic searches.

## Results

For the MSC with one sampled lineage per species, the full-tree results allow each species population to have its own finite positive pairwise coalescent rate and finite positive additive metric rate, shared by all lineages occupying that population. The root population lasts indefinitely. The explicit four-taxon integral formulas use common coalescent units.

1. **For any finite number of taxa, collapse each true full gene-tree edge shorter than any fixed finite threshold. The retained correct quartet remains strictly more probable than either retained alternative.** Thresholding occurs before quartet restriction.
2. More generally, the joint law of the correct quartet and the multiset of full internal-path edge lengths dominates either incorrect topology on every measurable set. A carrier-permutation coupling proves this; auxiliary descendant decorations and late arrivals are permitted. Any common nonnegative function of that multiset preserves weak ordering. This is an unnormalized comparison, not conditional stochastic dominance.
3. Explicit four-taxon integrals and positive witnesses give a separate proof for weights of the summed internal length. Independently collapsing each edge with probability `exp(−λℓ)` commutes with restriction. The exact criterion is `c(0)=1` and `c(x+y)=c(x)c(y)`.
4. Strict quartet ordering gives oracle statistical consistency of the exact maximum-quartet-score estimator, including the full-gene-tree anomaly zone. Under hard full-edge thresholds and exponential retention, union-of-input-splits candidate sets contain the true tree eventually almost surely. No heuristic optimization guarantee is claimed.

A hard full-tree threshold need not commute with restriction. Projectivity suffices for the quartet reduction. The bootstrap argument instead controls the probability of losing any true split at a locus.

## Prior work and novelty boundary

Springer et al. ask about collapse consistency. Molloy, Gatesy and Springer (2022) already settle the specified neutral retroelement model. Weighted ASTRAL (Zhang and Mirarab, 2022) already defines the support-path formula `1 − product(1 − support)` and studies an MSC-plus-error support model. We do not claim these constructions or consistency results as new.

The paper proves the full-path joint-measure dominance theorem and the hard full-edge threshold consequence for arbitrary taxon sets. The explicit four-taxon integrals and projectivity criterion remain supporting results. The new score counts a surviving quartet once per locus; insertion counts and multiple single-bipartition observations are different scores. See `docs/SEARCH.md` for the repository and literature audit.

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
python3 checks/check_gap_transfer.py
python3 checks/carrier_histories.py
python3 checks/quartet_weights.py checks/example.json --mode full-threshold --parameter 1
python3 checks/quartet_weights.py checks/example.json --mode poisson --parameter 1
python3 lean/scripts/sync_submission.py --check
python3 checks/check_package.py
python3 checks/package.py
```

The numerical checker uses SciPy. The reference weighting program uses only the Python standard library. It does not infer gene trees, estimate support, or optimize a species tree.

## Verification boundary

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Lean covers finite carrier invariance, quartet integrals, path identities, strict finite scores, coupling loss for signed margins, the failed-replicate bound and four-point stability. The general process coupling, concentration and consistency assertions use manuscript arguments.

See [the finite-sequence transfer](docs/FINITE_SEQUENCE_TRANSFER.md).
