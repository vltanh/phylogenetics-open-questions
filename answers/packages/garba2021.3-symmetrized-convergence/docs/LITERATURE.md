# Literature and repository audit

Audit date: 29 November 2026. Question: `garba2021.3`.

## Repository

The working base was `0960bcc7` on `main`. The audit searched all available remote
branches, complete reachable commit messages and historical paths. The root
session additionally inspected 286 pull requests. No prior directory or attempt
at `garba2021.3` or the symmetrized-convergence result was found.

The older `moulton2004.2` lower-bound and `moulton2004.3` upper-constraint
questions already have branch work, so they were excluded. Existing
`lueg2024.3`, `.4`, `.5`, and `.7` packages and the overlapping `garba2021.1`
were also excluded. This package does not extend those questions.

Commands included:

```sh
git log --all --oneline --regexp-ignore-case \
  --grep='garba2021.3\|symmetri.*convergence\|wald.*algorithm'
git branch -r
git log --all --name-only
```

## Primary sources actually inspected

1. Garba, Nye, Lueg, Huckemann (2021), *Information geometry for phylogenetic
   trees*, Sections 5.1, 5.2, and 6.
   https://doi.org/10.1007/s00285-021-01553-x
   The exact two-ended step uses proportions `1/(k-i+1)` and its complement on
   the current ambient geodesic. The implementation performs local gradient
   projection; the paper itself points out nonuniqueness and local minima.
   Section 6 leaves rigorous convergence properties open.
2. Jonas Lueg (2022), *Phylogenetic Forest Spaces*, dissertation, Chapter 8 and
   discussion. https://d-nb.info/1278715282/34
   This develops several numerical constructions, including a separate
   extrinsic path-straightening method. No proof of convergence of the 2021
   symmetrized successive scheme was located.
3. Lueg, Garba, Nye, Huckemann (2024), *Foundations of the wald space for
   phylogenetic trees*, Section 5.1 and discussion.
   https://doi.org/10.1112/jlms.12893
   It proves geodesic existence for the Gaussian geometry and introduces a
   combined successive-projection/straightening/refinement algorithm. The latter
   is not the unmodified 2021 construction investigated here.
4. Geomstats, `geomstats.metric_geometry.wald_space` source, inspected as the
   implementation's own documentation.
   https://geomstats.github.io/_modules/geomstats/metric_geometry/wald_space.html
   Its `SuccessiveProjectionGeodesicSolver` is a restricted same-grove numerical
   implementation. It does not supply a theorem establishing convergence of
   the original full-space algorithm.

Additional external-geometry reference for the proposed closure:
*A note on the existence of tubular neighbourhoods on Finsler manifolds and
minimization of orthogonal geodesics to a submanifold*, arXiv:1710.01699.
https://arxiv.org/abs/1710.01699
The Riemannian special case supports the local tubular/minimization input.
The global uniqueness near the identity still needs the separate compactness
argument provided in `CLOSURE_ARGUMENT.md`.

## Search terms

Both available search engines were used, including:

- `Garba Nye Lueg symmetrized algorithm information geometry geodesics Wald convergence`
- `"symmetrized algorithm" "wald"`
- `"wald" "successive projection" convergence geodesic`
- `"symmetrized" "geodesic" "Garba" convergence`
- `"wald space" projection algorithm convergence inconsistency`

No published proof or counterexample matching the uniform two-pair local
obstruction was located. This is a scoped novelty audit, not an assertion that
an exhaustive literature search can certify novelty.

## What is new and what is not

The general local-projection differential and the Gronwall method are standard.
The proposed contribution is the uniform exact non-geodesicity certificate for
this particular explicit two-pair pursuit field, valid for every positive
parameter at most 1/8, and its application route to the 2021 algorithm. The full
matrix/manifold specialization remains outside the formal claims. The broader
question is marked Partial accordingly.
