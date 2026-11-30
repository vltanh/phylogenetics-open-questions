# Repository and literature audit

Audit date: **November 29, 2026**. Base catalogue revision: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Problem selection

The source is [Matsen, Mossel and Steel (2008), *Mixed-up Trees*](https://doi.org/10.1007/s11538-007-9293-y), conclusion p.1138, with context at p.1127. The [primary author PDF](https://matsen.fhcrc.org/papers/matsen2008mixed.pdf) was read. The authors ask whether their large nonidentifiable CFN mixture regions persist for reasonable parameters and random sets of trees. A finite-band quartet phase transition is a concrete tractable part of that question with a constructive output.

The initial `matsen2008.3` disentangling candidate was discarded after an exact-ID search found [PR #42](https://github.com/vltanh/phylogenetics-open-questions/pull/42), which already approaches that problem. A broad search using only “mixture” had missed it. No files for that already-worked-on problem were added.

## Repository exclusion audit

The investigation used repository text searches, fetched-history searches, and all-state GitHub PR searches. Exact-ID and topic queries were both used, including `matsen2008.1`, “bounded CFN”, “CFN polytope”, “realistic branch lengths”, “nonidentifiability” and “mixture”. The parent agent independently searched available git history for the question ID across Markdown and TeX. No earlier attempt on `matsen2008.1` was found. This is a search result, not a guarantee that no unindexed discussion exists.

Representative reproducible history/text commands are:

```sh
rg -n 'matsen2008\.1|bounded CFN|realistic branch|CFN mixture polytope' .
git log --all -G 'matsen2008\.1' -- '*.md' '*.tex'
```

The all-state exact-ID PR search returned no `matsen2008.1` hits. Adjacent earlier PRs were inspected to avoid reusing their problem scope:

| Earlier work | Exclusion |
| --- | --- |
| [#39](https://github.com/vltanh/phylogenetics-open-questions/pull/39) | Star-mixture polytopes, including adjacent `matsen2008.2` |
| [#42](https://github.com/vltanh/phylogenetics-open-questions/pull/42) | Faster pair disentangling, `matsen2008.3` |
| [#174](https://github.com/vltanh/phylogenetics-open-questions/pull/174) | Molecular-clock mixture direction, adjacent `matsen2008.4` |
| [#153](https://github.com/vltanh/phylogenetics-open-questions/pull/153) | Equal-input contractions |
| [#272](https://github.com/vltanh/phylogenetics-open-questions/pull/272) | Four-state mimicry, `matsen2007.1` |
| [#227](https://github.com/vltanh/phylogenetics-open-questions/pull/227) | Equivariant span direction |

The machine-readable exact-ID outcome and scope exclusions are recorded in `checks/repository-audit.json`. Catalogue rows were not edited by this package.

## Primary literature and effect on the claim

| Source | What it already supplies | Effect on this result |
| --- | --- | --- |
| [Matsen–Mossel–Steel 2008](https://doi.org/10.1007/s11538-007-9293-y), Observations 20–21, Table 1, conclusion | Unrestricted quartet mixture intersections and volumes, using extreme edges | Source question; the current package imposes prescribed finite bands and does not re-claim unrestricted geometry |
| [Štefankovič–Vigoda 2007](https://www.cs.rochester.edu/~stefanko/Publications-new/J12.pdf), Sections 6.2–6.3, Proposition 17 and Lemma 18 | Positive finite two-class nonidentifiability and a restricted-edge linear test | Finite-length ambiguity and the familiar pairwise band separator are credited prior work |
| [Matsen–Steel 2007](https://doi.org/10.1080/10635150701627304) | A mixture on one topology mimicking another topology with finite parameters | Existence of reasonable finite-parameter mimicry alone is not a contribution |
| [Mossel–Roch 2012](https://doi.org/10.1214/11-AAP837), especially Remark 2.3 | Large-tree generic identifiability with a fixed class count, bounded lengths, and independently randomized leaf labels | Already partially answers the broad random-tree question; differs from arbitrary-class mixtures on one fixed quartet topology |

The exact connection to Štefankovič–Vigoda matters. Their restricted centered weights range from `a0` to `sqrt(a0−a0²)`. In fidelity coordinates `a=2a0`, `b=2sqrt(a0−a0²)`, giving `a²+b²=2a`. That is the pairwise boundary for a common all-edge band. A preliminary pairwise calculation in this investigation was therefore not promoted as a new theorem. The unused elementary `pair_sos` identity is only a credited supporting algebraic check.

Web searches covered the exact question, source-title citations, bounded-branch CFN mixtures, three-way/intersection geometry, nonidentifiability and mixture polytopes. No located primary source states the present exact three-way threshold together with its singleton boundary, forced positive-component support and explicit common seven-dimensional box. Historical priority remains subject to expert review; the package uses **Claimed** for this scoped advance and **Partial** for the catalogue question.

## Why the retained result is stronger than a witness

A single example would not settle whether overlap persists under a chosen band. The threshold gives necessity and sufficiency for *all* bounds in the stated range. Equality is fully classified, including every possible positive component. The strict side gives an exact positive-width family of common distributions and an explicit lifting algorithm for perturbations. The inward construction also removes reliance on endpoint choices relative to the originally prescribed intervals.

The literal hidden-root CFN distribution is linked to its Fourier coordinates in the Lean draft; overlap is defined by finite convex combinations, not by assumed representation certificates. This prevents the formal statement from taking the research conclusion as a hypothesis.

## Next questions

Unequal leaf-specific bands, a useful minimal-class bound for the full neighborhood, and a specified random-parameter measure are natural extensions. No volume proportion or prevalence statement is inferred from the existence of an open intersection. Those extensions were left open to keep this submission concrete and reviewable.
