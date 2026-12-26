# Selection and research record

Date: 2026-11-29. Catalogue baseline: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Priority and scope

This package addresses [`rhodes2025.6`](https://doi.org/10.1016/j.aam.2024.102804), the question of which network structures admit logDet anomalies and how common they can be. It was the second productive candidate in this batch, after `tinnik.3` (2024). The older `allman2023.6` (2023) metric-edge problem was investigated but parked when the first promising sufficient condition proved to be known.

The target is an exact finite-parameter characterization on one literal `3_2`-cycle, with an explicit mixture of common and independent inheritance. The existence of anomalies on this topology was already known. The contribution claimed here is the exact inheritance interval, exact correlation threshold, and a quantitative construction covering any prescribed compact interior inheritance interval at every fixed positive clock and every correlation below one.

This is not a classification of all network topologies or a prevalence estimate under a joint distribution of biological parameters. The interval width is a conditional measure in the inheritance coordinate, with all other parameters held fixed.

## Prior-work exclusions and attribution

The catalogue, repository, remote research branches and recent pull requests were screened before selecting this entry. Existing work on `ane2024.1`, `frohn2025.1`, `huber2025.2`, `xu2023.4` ([PR 15](https://github.com/vltanh/phylogenetics-open-questions/pull/15)); `allman2023.5`, `ectoblob.8`, `allman2025.1` ([PR 38](https://github.com/vltanh/phylogenetics-open-questions/pull/38)); `huber2018.3`, `xu2023.5`, `tinnik.6` ([PR 49](https://github.com/vltanh/phylogenetics-open-questions/pull/49)); `nanuq.3` ([PR 59](https://github.com/vltanh/phylogenetics-open-questions/pull/59)); `xu2023.3` ([PR 89](https://github.com/vltanh/phylogenetics-open-questions/pull/89)); and `huber2018.1` ([PR 102](https://github.com/vltanh/phylogenetics-open-questions/pull/102)) was excluded.

Two especially relevant comparisons are:

- [Allman, Baños and Rhodes (2022), Proposition 9](https://pmc.ncbi.nlm.nih.gov/articles/PMC9192096/) already establishes logDet anomalies on this three-cycle and explicitly supplies the rare-coalescence mechanism. Its limiting pair arrays are `q^2 F + (1-q^2) G` and `q F + (1-q) G`. This mechanism and its qualitative independent-inheritance consequences are prior work.
- The existing repository package `allman2022.2-logdet-triangle-bound` ([PR 24](https://github.com/vltanh/phylogenetics-open-questions/pull/24)) proves a normalized sister-distance bound. The Gram determinant work in `allman2019.1` ([PR 8](https://github.com/vltanh/phylogenetics-open-questions/pull/8)) is also separate. Neither is reproduced as a new result here.

The selected catalogue entry had no prior research package found in the screened history. This is not a guarantee of global novelty. The broad original question remains partially open.

## Parked investigation: metric edges (`allman2023.6`)

[Allman et al. (2024), Propositions 21--22](https://pmc.ncbi.nlm.nih.gov/articles/PMC11272829/) already identifies a cut-edge length as `-log(3 CF_minor)` whenever a quartet defines that edge, without a level restriction. [Allman et al. (2025), Remark 3](https://pmc.ncbi.nlm.nih.gov/articles/PMC12546270/) explicitly leaves blob-incident cut edges outside its metric identification result. No new inversion for a bridge without a quartet witness, or new nonidentifiability fibre, was obtained in this batch.

A tentative rooted reachability criterion also encountered a concrete obstruction: the binary tree-child graph with arcs `r->u, r->h, u->w, u->v, w->h, w->c, h->d, v->a, v->b` has bridge `u->v` and no leaf outside the descendants of `u`. Suppressing the root creates a triangle adjacent to that bridge. Thus the naive rooted version of the published semidirected witness criterion is unsound. A complete new characterization remains open.

The route was parked to preserve throughput. The separate `tinnik.3-rare-route-barrier/SELECTION.md` records it in more detail. No PR claiming to solve `allman2023.6` was prepared.

## Screened newer lead (`wicke2026.1`)

A possible median-characterization obstruction for level-1 network consensus was considered. The complete preprint was not accessible in this session, and the author implementation did not establish the necessary mathematical semantics. No theorem is claimed and no package is submitted for that lead.

## What remains open

The topology classification beyond this three-cycle, other substitution models, general forms of correlated inheritance, and joint biological prevalence remain open. The present conditional interval and rate bounds provide a quantitative test case for those broader questions.
