# Repository and literature audit

Audit date: November 29, 2026 (America/Chicago). This is a search record, not a guarantee that no relevant unpublished result exists.

## Repository exclusions

The question row is `garba2021.6`, in “Information geometry and evolutionary probability spaces.” Its status on the audited `main` base `0960bcc7` is `open`, with no attached draft.

The audit inspected every fetched remote-branch top-level path, all-revision history searches for `garba2021.6`, `projected mean`, and `extrinsic mean`, and current-source text. The primary agent also searched the full available pull-request history (286 PR records at the audit snapshot) and historical object paths. No prior attempt at this question was found. This includes unmerged work, not only `main`.

Existing work on `moulton2004.2`, `moulton2004.3`, `lueg2024.3`, `lueg2024.4`, `lueg2024.5`, and `lueg2024.7` was excluded. The simultaneous `garba2021.2` and `garba2021.3` work concerns different questions. Their respective discrete-geodesic and pursuit-field arguments are not results claimed by this package.

## Primary sources inspected

1. **Garba, Nye, Lueg and Huckemann (2021), Information geometry for phylogenetic trees.** [DOI](https://doi.org/10.1007/s00285-021-01553-x), especially §§5.1 and 6.
   - §5.1 and Figure 8 already state that closest-point projection from an arbitrary covariance target may be nonunique. The same paragraph warns about local minima and initialization dependence.
   - §6 proposes projecting the unique ambient Fréchet mean and asks for its properties.
   - This work does not claim novelty for arbitrary-target nonuniqueness. The new family consists of barycenters of two explicit positive-edge trees.
2. **Garba (2019), Information Geometry for Phylogenetic Trees, PhD thesis.** [Institutional repository](https://theses.ncl.ac.uk/jspui/handle/10443/4783), §6.4.3.
   - Describes a projected ambient mean and numerical experiments with covariance perturbations and tree samples.
   - No explicit generated-mean nonuniqueness theorem matching the present family was found.
3. **Lueg, Garba, Nye and Huckemann (2024), Foundations of the wald space for phylogenetic trees.** [DOI](https://doi.org/10.1112/jlms.12893).
   - Theorem 3.1.1 and Remark 3.1.2 give the multiplicative four-point representation.
   - Corollary 3.1.3 gives relative closedness in SPD space.
   - §5.3 treats numerical intrinsic Fréchet means and stickiness. It is not the projected ambient mean studied here.
4. **Lueg, dissertation (2023).** [German National Library copy](https://d-nb.info/1278715282/34), Chapter 8.
   - Studies projection and geodesic algorithms, and warns about local projection well-posedness.
   - No exact two-tree barycenter family as above was located.
5. **Moulton and Steel (2004), Peeling phylogenetic oranges.** [DOI](https://doi.org/10.1016/j.aam.2004.03.003).
   - Background for edge-product/tree-metric representations, not a projected affine-invariant mean theorem.

## Search queries

Two search systems were used, including stronger primary-source searches:

- `"wald space" "extrinsic mean"`
- `"wald space" "projection" "uniqueness"`
- `"Information geometry for phylogenetic trees" "mean" projection`
- `"wald space" "projection" "nonunique"`
- `"wald space" "projected" "mean" uniqueness`
- `"wald space" "non-unique" "mean"`
- `"Garba" "mean" "quartet"`
- `affine invariant metric nearest correlation matrix unique projection`

No retrieved source gave the present two-parameter family or the fixed-point/rearrangement/derivative proof. General metric projection, SPD geometry, equivariance of unique minimizers, and nearest-point existence in proper spaces are established background, not novelty claims.

## Precisely what remains unresolved

The original question is broad further work, so the directory is **Partial**. The package gives a concrete negative uniqueness result, an all-taxon forest extension, and a symmetry obstruction. It does not classify the full minimum set, give a practical globally optimal projection algorithm, prove intrinsic mean nonuniqueness, or settle intrinsic geodesic uniqueness. The formalization covers the exact finite score-interface theorem; broad SPD geometry and model-representation theorems remain explicit literature inputs.
