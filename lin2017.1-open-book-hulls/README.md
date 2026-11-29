# Finite geodesic hulls in open books of arbitrary dimension

**Catalogue target:** `lin2017.1`, with restricted-class results for `lin2017.2` and `lin2017.3`.

For an arbitrary finite sample in an open book **R^d × T_k**, with any spine dimension `d` and any number `k` of pages, this package gives the exact geodesic convex hull. In each page, take the ordinary convex hull of:

- the sample points on that page;
- all original sample points on the common spine;
- the spine crossings of all sample pairs on different pages.

No later crossing adds a new spine generator. The entire spine section is the ordinary convex hull of those spine seeds. Each page has at most `m + m²` listed generators for `m` sample points, and membership is one finite linear feasibility problem. The full hull is compact and is a finite polyhedral complex. Iterating the union of all geodesics reaches it in at most **min(d + 3, 1 + m + m²)** rounds. These are arbitrary-size theorems, not conclusions inferred from finite examples.

## Scope and source audit

This is an exact result for orthant spaces with **one branching factor**. It does not solve the closure or polyhedrality questions for general BHV tree space, products of independently branching trees, or arbitrary orthant complexes.

Primary sources inspected:

- Lin, Sturmfels, Tang and Yoshida, *Convexity in Tree Spaces*, [DOI 10.1137/16M1079841](https://doi.org/10.1137/16M1079841), [primary preprint](https://arxiv.org/abs/1510.08797), Section 3. The published Problem 9 (preprint Problem 8) asks about closed geodesic triangles; adjoining discussion asks about polyhedral cells and iterated geodesics. Their two-dimensional open-book example already shows that the original three geodesics need not form the hull.
- Takazawa and Sei, *Maximum likelihood estimation of log-concave densities on tree space*, [DOI 10.1007/s11222-024-10400-0](https://doi.org/10.1007/s11222-024-10400-0), Section 4.1. Their tripod × line upper-envelope calculation already uses pairwise spine crossings and retains the maximum scalar crossing. This is credited prior work. The present theorem retains the full compact spine polytope and works for arbitrary spine dimension and number of pages; it does not claim priority for the one-dimensional-spine method.
- Lubiw, Maftuleac and Owen, *Shortest paths and convex hulls in 2D complexes with non-positive curvature*, [DOI 10.1016/j.comgeo.2020.101626](https://doi.org/10.1016/j.comgeo.2020.101626), gives LP-based hull algorithms in single-vertex two-dimensional CAT(0) complexes. That setting permits more branching patterns; this package permits arbitrary dimension with a single common spine.
- Hotz et al., *Sticky central limit theorems on open books*, [DOI 10.1214/12-AAP899](https://doi.org/10.1214/12-AAP899), [primary preprint](https://arxiv.org/abs/1202.4267), provides the standard metric open-book model. The formalization uses its explicit unfolded coordinate geodesics.

The focused literature search did not find the arbitrary-dimensional finite generator and termination theorem in these sources. This is a scoped extension and formalization; no comprehensive novelty certification is asserted.

## Proof and exact model

The crossing of `(x,r)` and `(y,s)` on different pages is `((s*x + r*y)/(r+s),0)`. The proof shows that crossing a convex mixture with another point is a convex mixture of the generator crossings, with positive reweighted coefficients. Applying this twice proves closure under crossing for the proposed page polytopes. Zero-height input points and zero mixture coefficients are handled separately.

`BookConvex` requires ordinary convexity in each page, consistent copies of spine points, and inclusion of each cross-page crossing. These are precisely the ordinary unfolded geodesic rules; the definition has no finite-generation, closure, or target-theorem assumption. `Reach` records actual within-page segments and the two pieces of each cross-page geodesic. Spine copies can be relabeled without consuming an iteration.

The proof of finite termination uses a finite-polytope induction. Carathéodory's theorem reduces each target point to at most `d+2` generators, yielding the `d+3` round bound. The bound is conservative, not claimed sharp. Compactness is proved for every coordinate page and for their union embedded as `(x,r*e_i)` in `R^d × R^k`. This has the same topology as the intrinsic open-book metric, whose distances lie between the ambient distances and √2 times those distances. The standard metric identification is explained in the paper and cited as background; no metric quotient construction is included in Lean.

## Files and validation status

- `docs/paper.tex`: complete draft paper; `docs/paper.pdf` is produced during repository integration.
- `lean/OpenBookHulls/Defs.lean`: shared sample, model, hull, generator, and iteration definitions.
- `lean/OpenBookHulls/Algebra.lean`: crossing identities and convex-hull lifting, including degenerate spine cases.
- `lean/OpenBookHulls/Main.lean`: exact hull and spine formulas.
- `lean/OpenBookHulls/Finite.lean`: generator count, finite iteration bounds, LP membership and compactness.
- `lean/palomar/OpenBookHulls/`: independent Challenge, matching Solution, comparator configuration, and formalization metadata.
- `checks/hull.py`: exact rational generator construction, LP export, small reference membership solver, and exact certificate checkers.
- `checks/verify.py`: exact rational closure and example checks, definition synchronization, and source scan.

**This is an uncompiled Lean draft.** Source inspection found no proof holes or added axioms in the library or Solution. The Challenge intentionally has eight admitted target statements. Lean elaboration/kernel checking, the axiom audit, and the Palomar comparator have **not** been run; the package is prepared for these steps, not claimed accepted or kernel verified. Lean and Mathlib are pinned to `v4.37.0-rc1`.

Run the executable checks from this directory:

```sh
python checks/verify.py
python checks/hull.py checks/example.json
python lean/scripts/sync_challenge_defs.py --check
```

The example has three sample points on three pages with a two-dimensional spine. Each page hull is a tetrahedron, so the geodesic triangle has dimension three. `checks/results.json` records exact identity and membership certificate counts. These computations supplement the proof and do not replace kernel checking.

The LP generator is polynomial-size. The bundled reference membership solver enumerates candidate independent bases and is exponential in dimension; a general rational LP solver can use the exported system for polynomial-time membership. Feasible weights and Farkas separating vectors can be checked exactly by the supplied functions.

## Palomar handoff

The Challenge imports only `Mathlib` and embeds synchronized definitions. Its Solution imports the proof library and supplies the same eight statements without importing the Challenge. The comparator permits only `propext`, `Quot.sound`, and `Classical.choice`. Before submission, run the pinned Lean build, `lean/scripts/Audit.lean`, and the comparator; address any elaboration errors rather than treating the source audit as execution.

## Remaining boundary

The argument relies on one shared singular spine. A geodesic through several different branching faces need not have the same projective averaging rule. General `lin2017.1–3` remain open here. No tentative generalization is included as a theorem or a Palomar target.
