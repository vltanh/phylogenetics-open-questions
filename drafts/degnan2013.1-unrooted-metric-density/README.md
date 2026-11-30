# A reference measure for unrooted coalescent branch lengths

**Question:** [`degnan2013.1`](../../questions.tsv), from Degnan (2013), introduction p. 574.
**Status:** partial progress; research draft.
**Verification:** source review and exact computational checks; Lean compilation and kernel verification have not been run.

## Result and model

For a fixed species tree, with positive deterministic population mutation rates shared by every lineage in a population/time interval, the weighted unrooted genealogy has a density on an `(n−1)`-dimensional stratum. It is singular relative to ordinary `(2n−3)`-dimensional edge-coordinate volume for `n ≥ 3`. Multiple uniquely labelled samples per species are allowed.

For root subtrees `L,R`, define

```
D(leaf) = E(leaf) = 1
D((L,R)) = D(L) E(R) + E(L) D(R)
E((L,R)) = D((L,R)) + E(L) E(R).
```

The root-suppression factor is `J = 2 sqrt(D(L) D(R))`. The messages take `O(n)` integer arithmetic operations; no linear bit-complexity claim is made. On a cell fixing the population/time interval of every merger, multiply `J` by the mutation rate at each merger. Dividing the standard rooted event-time density by this factor gives the density relative to normalized intrinsic Hausdorff measure on that cell's image. The two-tip case has equal input/output dimension.

The prototype recovers a calibrated rooted metric and coalescent times from an exact unrooted metric under the specified species model. It returns an exact rational prefactor, integrated hazard, and squared Jacobian, plus a convenience floating-point log density. This is a conditional density for fixed model parameters. Unknown parameters can change the supporting affine planes, and estimated branch lengths generally require an observation-error model.

## Prior work and contribution

The open question is from [Degnan (2013)](https://doi.org/10.1093/sysbio/syt023). The rooted density is credited to [Rannala and Yang (2003)](https://doi.org/10.1093/genetics/164.4.1645). Leaf correction and weighted-gene-tree identifiability are credited to [Dasarathy, Mossel, Nowak, and Roch (2022)](https://doi.org/10.1007/s00285-022-01731-5); midpoint rooting is also background. The proposed contribution is the explicit all-size root-suppression normalizer, its recursive energy calculation, and a reference-measure-correct transfer of the rooted density. The audit of later literature and precise originality boundary appear in the paper.

## Files and correspondence

| File | Purpose |
|---|---|
| `docs/paper.tex`, `docs/paper.pdf` | Eight-page manuscript and bibliography |
| `lean/UnrootedDensity/Defs.lean` | Theorem-free canonical recursive trees, real edge vectors, inverse maps, energies and factors |
| `lean/UnrootedDensity/Geometry.lean` | Actual tree codec, dimensions, calibration, square completion, pivot products and column scaling |
| `lean/UnrootedDensity/Measure.lean` | Measurability and actual Mathlib measure equalities for density transfer |
| `lean/palomar/UnrootedDensity/` | Challenge, Solution, comparator and v0.4 metadata |
| `lean/scripts/Audit.lean` | Axiom-audit commands supplied for a future Lean run |
| `checks/density.py` | Exact-rational species-model and metric-density prototype |
| `checks/verify.py`, `checks/results.json` | Independent exact computational evidence |
| `checks/check_package.py`, `checks/package-results.json` | Static signatures, imports, metadata and source-placeholder checks |
| `submission/` | Reproducible source archive, manifest and SHA-256 checksums |

| Numbered paper statement | Exact Lean coverage |
|---|---|
| Theorem 1 | Counts, all-size actual edge encoding/decoding, injectivity and leaf calibration |
| Proposition 2 | Positive affine coordinate inverse, actual rate-chart inverse and injectivity |
| Theorem 3 | Exact actual edge energy, recursive square completions and all pivot products |
| Proposition 4 | Arbitrary finite matrix column-rate determinant identity and positive scalar factors |
| Theorem 5 | Equality of pushforward measures for any measurable density, specialized to the actual tree chart, plus finite sums |

Thirty Challenge/Solution statements have identical signatures and map to these statements. Challenge imports only the canonical definitions. Its thirty intentional `sorry` placeholders are absent from the library and Solution; the Solution imports the proved source drafts. The comparator requests the usual `propext`, `Quot.sound`, and `Classical.choice` dependency allowance. This is a configuration, not an executed axiom audit.

### Exact formalization boundary

The paper proves the arbitrary-tree Gram interpretation of its energy decomposition by determinant-one shears. The Lean draft proves the actual tree-energy identity and pivot products, but does **not** yet construct the arbitrary-shape shear matrix and identify its `Matrix.det` with the root-suppression factor. The geometric area formula and the rooted MSC stochastic construction are cited mathematical inputs, not reconstructed Lean proofs. The Python graph implementation is not formally refined. The genuine formal density theorem is a measure equality; its hypotheses do not contain the density conclusion.

Accordingly, neither the full MSC Hausdorff-density conclusion nor the present Lean source is described as kernel verified. Source review, finite checks, and future elaboration are distinct verification levels. Lean compilation, an executed axiom audit, Comparator, NanoDa, independent human proof review, original-author endorsement, and external submission have not been performed.

## Reproduce

Python 3.11+ and SymPy are used for exact checks. PyYAML and jsonschema are needed for metadata validation.

```sh
python checks/verify.py
python checks/check_package.py
python checks/package_submission.py
```

To validate against an official downloaded v0.4 schema, use:

```sh
python checks/check_package.py --schema /path/to/v0.4.schema.json
```

To regenerate the paper on an ordinary TeX installation:

```sh
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Optional future formal verification, which was not run for this draft:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The pinned environment is Lean/Mathlib `v4.37.0-rc1`. Challenge and Solution deliberately redeclare the same public names in separate modules and must not be imported together in an audit file.

## Checks and remaining questions

The exact checker passes all 191 unlabelled binary rooted shapes with 2–10 leaves, including direct Gram ranks/determinants and 191 rational column-scaled determinants. It passes 168 exact metric-to-event-time round trips (60 with multiple samples per species), 168 independent active-lineage hazard comparisons, 48 rate-integral finite-difference Gram checks, and 3 symbolic three-tip density normalizations. These checks do not replace the all-size proofs.

The broad catalogue question remains partial. Stochastic lineage-specific rates, mixtures whose supports overlap, reticulate population paths, and gene-tree estimation error remain open here. The immediate formal extension is the arbitrary-tree matrix identification and a geometric area-formula specialization.
