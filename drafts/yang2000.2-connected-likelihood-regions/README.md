# Connected maximum-likelihood regions

**Catalogue status: Partial. Mathematical statements: Claimed, independently agent-reviewed; human review pending. Lean: source-reviewed, uncompiled draft.**

Question `yang2000.2` asks whether each tree topology has a contiguous region of the sample space under maximum likelihood beyond Yang's three-species example ([2000, §5(a)](https://doi.org/10.1098/rspb.2000.0974)).

## Result

Let `M` be any model in a finite multinomial simplex, and let `A ⊆ M` be a nonempty path-connected set of distributions for one topology or specified stratum. Then the datasets having **an attained finite global maximum-likelihood fit in `A`** form a path-connected region.

If `q` fits data `p`, move along `p(t) = (1−t)p + tq`. The same `q` stays optimal and becomes the unique maximizing distribution for every `t > 0`. Connect fitted endpoints within `A` to obtain a path between any two winning datasets. The proof handles zero frequencies and zero model probabilities with explicit support conditions.

Further results:

- Strict topology-winning regions are path-connected when the exclusive distribution core is path-connected and disjoint from the competing models. Pointwise strict comparisons become strict optimized-score comparisons when competitors attain their maxima.
- Any choice between tied maximizing distributions works, even a discontinuous selector, if topology labels are fixed on the distributions and their fibers are path-connected.
- The optimizer incidence space strongly deformation retracts to the distribution stratum.
- A quantitative interpolation margin holds for uniformly approximate fits.
- A literal finite-generator theorem proves normalization, continuity and connectedness for arbitrary finite observation maps. Finite-state Markov trees of every size are instances by pre-sampling root and edge responses.

## Scope and literature

**An ingredient is already answered in the literature:** Alexandr and Heaton's [Logarithmic Voronoi cells (2021)](https://doi.org/10.2140/astat.2021.12.75) establishes convexity of individual inverse-likelihood cells. Gibbs' inequality and affine likelihood comparisons are classical. This package credits those facts and develops their application to Yang's question; it does not claim a new convexity theorem.

The original wording does not specify labels at overlapping or degenerate model strata. We therefore retain **Partial**, with exact theorems for the three interpretations above. Arbitrary nonidentifiable mixture labels, arbitrary compactifications, unattained maxima, and finite alignment grids are not settled. A connected model can have a disconnected **exclusive** core; that distinction is essential. No fast global optimizer or convexity of a topology region is claimed.

## Deliverables

- [Draft paper](docs/paper.pdf), [LaTeX](docs/paper.tex).
- [Theorem map and formalization boundary](THEOREM_MAP.md).
- [Repository and literature audit](PRIOR_WORK.md), including the parked structural-consensus avenue and older exclusions.
- [Lean library](lean/MLRegions/), pinned to Lean/Mathlib `v4.37.0-rc1`.
- [Standalone Challenge](lean/palomar/MLRegions/Challenge.lean), [Solution](lean/palomar/MLRegions/Solution.lean), [comparator](lean/palomar/MLRegions/comparator.json), and official v0.4 [metadata](lean/palomar/MLRegions/formalization.yaml).
- [Reproducible Palomar archive](submission/yang2000.2-connected-likelihood-regions.tar.gz) and [submission instructions](PALOMAR.md).

## Verification

`python checks/verify.py` performs independent exact rational generator and likelihood comparisons. `python lean/scripts/sync_palomar.py --check` checks literal Challenge/Solution synchronization. `python checks/package.py --check` checks the complete archive and manifest. The metadata schema and source admission audit are checked by `checks/source_audit.py`.

No Lean compilation, axiom command, comparator run, NanoDa verification, or Palomar submission has been performed. The proof library and Solution contain no `sorry`, `admit`, or added axioms; the Challenge has 19 intentional target placeholders. Source review is not a kernel-verification claim.

The main general theorem uses actual likelihood functions and actual `IsPathConnected`; neither connectedness of the output region nor a winning-segment assertion is assumed. The finite-generator theorem uses actual finite sums and products. Standard model interpretation and attainment facts are separated in the paper and theorem map.

License: Apache-2.0, as in the repository. Prepared with OpenAI Codex; original authors have not been contacted and no endorsement is implied.
