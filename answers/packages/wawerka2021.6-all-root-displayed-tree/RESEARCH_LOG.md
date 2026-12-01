# Selection, source audit, and rejected directions

Audit date: 29–30 November 2026. The repository's preexisting work was
checked before selecting this target. This is a bounded novelty audit, not
a claim that every publication in the field has been searched.

## Selected question

**wawerka2021.6 — Claimed:** extend the dynamic program to unrooted gene
trees. Source: [Wawerka et al., WABI 2021](https://doi.org/10.4230/LIPIcs.WABI.2021.17),
conclusion, p. 17:16. The journal version repeats the same direction on
p. 22: [Wawerka et al. 2022](https://doi.org/10.1186/s13015-022-00218-8).
Catalogue `wawerka2022.6` is therefore recorded as a duplicate relationship
only; it receives no second directory or claim.

The authors describe the unrooted extension as within reach. The concrete
advance here is a complete directed-component implementation preserving
their conflict-free stopping certificate, together with a weighted
multiple-gene extension requiring one common displayed tree. Simply
enumerating roots separately was rejected as too weak.

## Primary sources examined

1. **Wawerka et al. (2022), full text and PDF.**
   [Publisher](https://link.springer.com/article/10.1186/s13015-022-00218-8);
   [PMC](https://pmc.ncbi.nlm.nih.gov/articles/PMC9119282/).
   Equation (1) fixes the edge-sum DC score, which can be negative on
   multilabelled genes. Proposition 9 gives regular-scenario attainment;
   Theorem 12 gives the lower bound; the DP section and Theorem 17 give
   the concrete row recurrence and usage rules. The branching section gives
   the rooted conflict search. We use only union coverage of deletion
   branches, since distinct switchings can display the same tree.
2. **Górecki and Eulenstein (2012).**
   [Primary publisher chapter](https://doi.org/10.1007/978-3-642-32241-9_45).
   Its abstract already states a linear-time all-root DC algorithm for a
   fixed species tree. Thus we make no novelty claim for fixed-tree
   rerooting or for the resulting exhaustive-switching complexity bound.
3. **Tiuryn, Rutecka and Górecki (2024).**
   [Full primary article](https://doi.org/10.1007/s10878-024-01181-3),
   *Phylogenetic network-assisted rooting of unrooted gene trees*.
   This uses support/voting over root splits inferred from a network,
   including plateaux of unrooted reconciliation. It is a different
   objective from minimizing DC against one displayed tree shared across
   genes. Its 2022 conference precursor is
   [Rooting Gene Trees via Phylogenetic Networks](https://doi.org/10.1007/978-3-031-22105-7_37).

Searches combined the original question, paper titles, author names,
“unrooted”, “conflict resolution”, “displayed tree”, and “deep coalescence”.
No retrieved later source supplied the shared-row conflict algorithm and
common-switching theorem stated here. This evidence supports the stated
claim, while the cited established components remain explicitly credited.

## Earlier candidates not pursued

| Candidate | Evidence and decision |
|---|---|
| `libeskindhadas2009.4`, bounded host switches | The catalogue asks for heuristics/approximation, with bounded switch counts suggested. Existing repository [PR 171](https://github.com/vltanh/phylogenetics-open-questions/pull/171), `libeskindhadas2009.2-fixed-time-cophylogeny`, already proves fixed-host/fixed-time feasibility NP-complete in instances requiring **zero switches**. Repackaging bounded-switch hardness would duplicate prior work. A generic factor/width DP would overlap [PR 236](https://github.com/vltanh/phylogenetics-open-questions/pull/236), `libeskindhadas2009.3-reticulate-separator-dp`. No new approximation guarantee was established, so this direction was stopped. |
| `ovadia2011.1`, improved cophylogeny heuristics/approximation | Broader than the bounded-switch question and unsupported by a distinct new theorem in the available work. No claim made. |
| `oberprieler2017.8`, replace allele enumeration with a heuristic | [AllCoPol (2020)](https://doi.org/10.1186/s12859-020-03750-9), [primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC7542712/), already develops heuristic optimization for the permutation approach. Rejected as previously worked. |
| `wawerka2021.5`, other cost functions | The 2022 source already includes a duplication-cost extension. Rejected as a fresh target. Duplication-loss would need its own complete semantic treatment. |
| General non-tree-child deletion correction | This is a distinct catalogue direction and has prior repository work. The present solver validates and retains the original tree-child scope. |

## What remains outside this result

- The source's level-`k` decomposition does not automatically transfer to
  globally selected roots or a common multiple-gene switching. No such
  stronger exponent is claimed.
- The algorithm returns one optimal tuple; it does not enumerate all
  jointly optimal rootings or compute an exact per-root profile at the same
  bound. The complete **relaxed** profile is computed.
- Arbitrary networks, species-network inference itself, statistical
  consistency, negative-weight certificate bounds, and general cost
  functions are separate questions.
- The 2022 article also treats duplication cost. This package formalizes
  the shared-row identity and the certificate transfer for deep coalescence.
  Its graph/LCA semantic prerequisites come from the published rooted
  results.
