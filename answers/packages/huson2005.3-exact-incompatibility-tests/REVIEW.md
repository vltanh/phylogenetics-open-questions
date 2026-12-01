Current verification: all 8 original targets, whole audit and actual con-ron/NanoDa/Lean passed; scope remains Partial. See [docs/AUDIT.md](docs/AUDIT.md). The following is the original research/source-review provenance.

# Review and exact scope

## Mathematical audit

- A null-compatible support extends to a maximal one by a finite cardinality argument. Rejection then requires a null exceedance outside that maximal support.
- For a maximal support, every outside coordinate has a conflicting neighbour inside. Sending the inside signals through the natural-number amplitudes produces increasing rejection events with union exactly the outside-exceedance event. This proves a supremum, with no unjustified finite-amplitude attainment claim.
- The independent formula is derived from actual independence of the random functions, via a complement and a finite intersection. The formula is not assumed as the model definition.
- Homogeneous calibration uses the **smallest maximal** compatible support. The path on three vertices checks that replacing this by a maximum independent set is wrong.
- Heterogeneous circular calibration maximizes the product of CDF factors on a triangulation. Dividing the total product by this maximum minimizes the outside product. The CLI excludes zero CDF factors only because this ratio requires a positive denominator; the general theorem permits them.
- The Bellman proof uses the explicit recursion, nonnegative products, and strict decrease of interval lengths. Its hypotheses are exactly the upper and attaining conditions satisfied by taking a finite maximum. The classical cubic polygon algorithm is credited.
- The paper's measurable-random-vector theorem is included in the Lean result. Without measurability, the latter is a slightly stronger outer-measure identity, since Mathlib's monotone continuity theorem applies to arbitrary increasing sets.

The parent agent independently checked the general proof and the relevant Mathlib declaration signatures. No kernel acceptance is inferred from this review.

## Fidelity

All eight Challenge declarations have exactly the same headers as Solution declarations. Shared definitions are copied byte-for-byte from `Defs.lean`. The proof modules and Solution contain no admitted proof or additional axiom declarations. `check_alignment.py` checks these properties.

Every numbered new paper statement has a direct correspondence in README. Classical split/polygon duality and elementary Gaussian CDF specialization are background. Python runtime and rational arithmetic are separately checked, not formally extracted.

## Primary-source audit

- Huson and Bryant (2006), DOI `10.1093/molbev/msj030`: exact source of the confidence-network rule and the inadequate-power question. The manuscript retains their test's incompatible-pair event.
- Cherryh, Minh, and Lanfear (2021), preprint DOI `10.1101/2021.02.16.431544` and author repository `https://github.com/caitlinch/treelikeness`: existing tree-proportion/parametric-bootstrap alternative. This prevents a claim that tree-likeness testing was otherwise unaddressed.
- Bryant and Huson (2023), DOI `10.3389/fbinf.2023.1178600`: modern NeighborNet weighting methods and fixed circular split definitions. No speed-up over its NNLS algorithms is claimed.
- Mulzer and Rote (2008), arXiv `cs/0601002`: classical polygon dynamic program, with credit to Gilbert and Klincsek. The triangulation method itself is not claimed as new.

Targeted searches did not locate the exact maximal-compatible-support calibration formula. This is not a guarantee of novelty.

## Remaining gates

Lean compilation, axiom inspection, default-kernel and NanoDa verification, and Palomar Comparator have not run. The package is prepared for those checks. No external submission has been made.

The original question remains partial: estimator noise law, data-dependent ordering/threshold selection, correlated computational calibration, and practical power under biological models still require work.
