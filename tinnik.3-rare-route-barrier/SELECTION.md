# Selection and research record

Date: 2026-11-29. Catalogue baseline: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Priority and scope

This package addresses [`tinnik.3`](https://doi.org/10.1186/s13015-024-00266-2), the 2024 question about practical identifiability of **internal blob structure** from noisy biological data. It was the first productive candidate in this batch: a concrete information-theoretic barrier has implications for every inference method, and the construction avoids making individual inheritance probabilities small.

The two networks have the same tree of blobs. The result concerns their different internal blob structures; it is not a lower bound for recovering the contracted tree of blobs. The arbitrary-level class includes reticulation stacks. The result does not establish the same obstruction in a tree-child or galled subclass.

The second productive candidate was `rhodes2025.6`, concerning logDet anomalies. It has a separate directory and pull request. The older metric-edge question was investigated first but parked when the promising sufficient condition turned out to be published already.

## Prior-work exclusions

We screened the catalogue, the current repository, remote research branches and recent pull requests. The following existing work was excluded from this batch:

| Existing work | Reason to exclude |
| --- | --- |
| [PR 15](https://github.com/vltanh/phylogenetics-open-questions/pull/15): `ane2024.1`, `frohn2025.1`, `huber2025.2`, and the parked `xu2023.4` route | Root-blob positivity, quartet reconstruction and its noise bound, and the known distance certificate had already been investigated. |
| [PR 38](https://github.com/vltanh/phylogenetics-open-questions/pull/38): `allman2023.5`, `ectoblob.8`, `allman2025.1` | Closure amplification, anomaly scoring and displayed-tree topological obstructions had already been investigated. Its update to the known status of `allman2023.6` was not a solution of that question. |
| [PR 49](https://github.com/vltanh/phylogenetics-open-questions/pull/49): `huber2018.3`, `xu2023.5`, `tinnik.6` | Quarnet hardness, average-distance split identifiability and correlated-inheritance genericity had already been investigated. |
| [PR 59](https://github.com/vltanh/phylogenetics-open-questions/pull/59): `nanuq.3` | Dependent quartet testing had already been investigated. |
| [PR 89](https://github.com/vltanh/phylogenetics-open-questions/pull/89): `xu2023.3` | Pairwise Jukes--Cantor collisions for small cycles had already been investigated. |
| [PR 102](https://github.com/vltanh/phylogenetics-open-questions/pull/102): `huber2018.1` | Dense level-1 quarnet reconstruction had already been investigated. |
| [PR 24](https://github.com/vltanh/phylogenetics-open-questions/pull/24): `allman2022.2` | The normalized logDet sister-distance bound is separate prior work, not a contribution of this batch. |
| [PR 8](https://github.com/vltanh/phylogenetics-open-questions/pull/8): `allman2019.1` | Nonreversible Gram determinant inequalities had already been investigated. |

This screening establishes a reason to investigate these two untouched catalogue entries; it is not a guarantee of global novelty. Relevant published results are credited in each paper. Neither broad catalogue question is claimed completely solved.

## Parked investigation: `allman2023.6` (2023)

The question asks whether lengths of edges between blobs can be identified and effectively estimated, especially when an endpoint belongs to a nontrivial blob. Three primary sources control the starting point:

- [Allman et al. (2023), Discussion](https://pmc.ncbi.nlm.nih.gov/articles/PMC10062380/): a four-taxon nonidentifiability example is already known.
- [Allman et al. (2024), Propositions 21--22](https://pmc.ncbi.nlm.nih.gov/articles/PMC11272829/): whenever four taxa define a cut edge, its discordant quartet concordance factor is `exp(-t)/3`, without a level restriction. The level-1 paper also characterizes the existence of such witnesses and its exceptional cycles.
- [Allman et al. (2025), Theorems 4.5--4.6 and Remark 3](https://pmc.ncbi.nlm.nih.gov/articles/PMC12546270/): the positive results for galled tree-child networks do not identify every cut-edge length incident to a blob.

A reachability/dominator characterization of a quartet-defining witness was explored. For a rooted bridge `u -> v`, leaves exclusively descended through each child of `v`, a leaf through the other child of `u`, and an outgroup outside the descendants of `u` appear sufficient. A converse and compatibility with semidirected induced-network suppression were not proved.

There is a useful obstruction to a naive rooted criterion. Consider arcs

```text
r -> u, r -> h, u -> w, u -> v, w -> h,
w -> c, h -> d, v -> a, v -> b.
```

This is a rooted binary tree-child network; `h` is hybrid and `u -> v` is a bridge. Its adjacent rooted arcs are tree arcs, but every leaf is descended from `u`. Suppressing the root creates the triangle `u-w-h-u`, so the corresponding semidirected edge is adjacent to a hybrid arc. A direct rooted translation of the published witness criterion would therefore be incorrect.

No new inversion for an edge without a witness, and no new positive-dimensional nonidentifiability fibre, was established. The route was stopped instead of repackaging the known sufficient condition. A useful next attempt is to derive the quartet-CF map for a specific galled tree-child bridge with no defining quartet and either invert its length or exhibit a fibre on which that length varies.

## Screened lead: `wicke2026.1` (2026)

A possible obstruction to a componentwise feature-distance median characterization of level-1 network consensus was considered. The complete preprint could not be retrieved in this session, and the author implementation alone did not establish the precise mathematical semantics needed for a theorem. No result or submission is claimed. This newer question was not allowed to displace the two older, productive routes.

## What remains open

The rare-route construction gives a worst-case family and distinguishes the displayed-tree experiment from a single fixed-quartet experiment. It does not give a universal practical-identifiability criterion, an inference algorithm for arbitrary blobs, or a lower bound of order `4^r` for observing all quartets jointly. Extending the obstruction to additional structural subclasses, and determining sharp attainable rates under realistic sequence observation, remain separate problems.
