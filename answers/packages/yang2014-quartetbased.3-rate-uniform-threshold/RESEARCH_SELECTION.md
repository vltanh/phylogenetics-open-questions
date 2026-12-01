# Selection and stopped routes

## Scope and inventory

This round targets theoretical entries in the `network` hub's **Quartet and
quintet inference** family. The catalogue was read at main commit
`0960bcc7ac47dc7e28b8be676aaefecac5665507`. On November 29, 2026, the review
also checked 213 pull requests, 229 fetched remote references, and 62 distinct
root research ledgers. Catalogue rows alone do not describe all work in open
PRs. The inventory is a duplicate-work screen, not an exhaustive certification
of publication priority.

## Chosen order

| Priority | Question | Reason for selection | Precise boundary |
| --- | --- | --- | --- |
| 1 | `yang2014-quartetbased.3` (2014) | An older, explicit question about mutation rate, branch length and the actual split-filtering threshold; a sharp classification is tractable. | Equal-pendant Jukes-Cantor quartets, finite mixtures and a concrete asymmetric obstruction; general networks and general substitution models remain open. |
| 2 | `qs-net.1` (2019) | A named computational bottleneck admits a concrete sparse algorithm with exact output. | Seven-taxon 3\|4 tabulation; the complete QS-Net expansion is not given a new worst-case bound. |
| 3 | `nanuq-plus.3` (2025) | After older routes were screened or stopped, bounded quartet-estimation error offered a complete local characterization and an executable diagnostic. | An explicit local three-state error model; estimating its error cap or constructing one coherent error process on all gene trees remains open. |

Three agents pursued the questions independently; the coordinating agent
checked source semantics, derivations, implementations and paper-to-Lean
alignment. Each deliverable belongs in a separate directory and PR.

## Earlier questions screened out

- **`qnet.2`:** [SuperQ](https://doi.org/10.1109/TCBB.2013.8) already develops
  the proposed quartet-based supernetwork extension of QNet.
- **`durand2011.2`:** later work already addresses distinguishing admixture
  from ancestral structure, including
  [Lohse and Frantz (2014)](https://doi.org/10.1534/genetics.114.162396) and
  [Theunert and Slatkin (2017)](https://doi.org/10.1093/gbe/evx018). No claim of a new
  general solution is made here.
- **`yang2014-quartetbased.2`:** a straightforward blockwise ancestral-state
  dynamic program overlaps existing network parsimony methods. That route
  was not developed into a research claim.
- **`snaq.2` and `snaq.4`:** the basic species-constraint and hybrid-direction
  operations considered in triage already exist in the SNaQ/PhyloNetworks
  ecosystem. See the [current SNaQ documentation](https://juliaphylo.github.io/SNaQ.jl/stable/)
  and [PhyloNetworks internals](https://juliaphylo.github.io/PhyloNetworks.jl/stable/lib/internals/).
  This is not a claim that every possible constrained-search problem is solved.
- **`nanuq.1`:** [NANUQ+](https://doi.org/10.1186/s13015-025-00274-w)
  automates the original interpretation stage.
- **`nanuq.2`:** the hexagon/rhombus-flip route was already investigated and
  parked in [PR 49](https://github.com/vltanh/phylogenetics-open-questions/pull/49),
  with overlap with classical split-network geometry. It was excluded.
- **`nanuq.3`:** dependence-aware quartet evidence already has
  [PR 59](https://github.com/vltanh/phylogenetics-open-questions/pull/59).
- **`nanuq.5`:** the earlier literature audit records the existing TINNiK
  treatment in [PR 24](https://github.com/vltanh/phylogenetics-open-questions/pull/24).
- **`allman2024.1` and part of `.3`:** stochastic triangle coordinates already
  have [PR 20](https://github.com/vltanh/phylogenetics-open-questions/pull/20).
- **`allman2025.1`:** the displayed-three-blob obstruction already has
  [PR 38](https://github.com/vltanh/phylogenetics-open-questions/pull/38).

## Stopped during this round

For **`banos2019.2`**, a bounded-error reconstruction approach would branch
on a bounded local obstruction to dense quartet-network realizability.
The unresolved obligation is to prove the required obstruction theorem for
the *observable* quartet types in Banos's model. Recognition results for
richer quarnets do not automatically establish that theorem. No recovery
algorithm or parameterized running-time theorem is claimed for that route.
The agent moved to `nanuq-plus.3` after recording the gap.

The QS-Net investigation also distinguished the published six-taxon
initialization from the released implementation, which initializes seven-taxon
splits. A counterexample to the former is not presented as a bug in the latter.

## Verification vocabulary

The deliverables contain mathematically and source-reviewed **uncompiled Lean
drafts**. Static checks and exact computations are reported separately from
Lean elaboration, kernel replay, Comparator, NanoDa and external submission.
Those latter steps are not claimed to have run in this round.
