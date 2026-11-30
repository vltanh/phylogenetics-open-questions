# Selection, provenance, and research checkpoint

Date: 29 November 2026 (America/Chicago). Catalogue question: `scotland2015.1`.
This directory alone belongs to the present question. No global catalogue files
were changed by this research agent.

## Selection and exclusion check

The catalogue identifies the source as Scotland and Steel (2015), Discussion,
p. 498, DOI [10.1093/sysbio/syv008](https://doi.org/10.1093/sysbio/syv008).
The question asks for a multistate extension of their binary compatibility and
parsimony analysis, recognizing that pairwise multistate compatibility is
insufficient for joint compatibility.

The parent refreshed origin before selection. A scan of 229 remote references
found no directory or Markdown record naming `scotland2015.1`. GitHub PR searches
for this identifier found no earlier attempt. The same scan and connector search
found `scotland2015.2` already addressed by
[PR185](https://github.com/vltanh/phylogenetics-open-questions/pull/185), a binary
parsimony obstruction. That result and its quartet gadget are not used or
repackaged here. This is a dated repository exclusion check, not a guarantee
that no unpublished work exists elsewhere.

Other plausible candidates were excluded before development:

| Candidate | Reason excluded |
| --- | --- |
| `gascuel2010.1` | PR145 records finding a prior monotonicity proof in Heyang Li's ancestral reconstruction report; not an untouched open result. |
| `steel2006.2` | Steel's updated conjecture list records Chai and Housworth's 2010 solution to the logarithmic binary-character question. |
| `scotland2015.2` | Already treated by PR185. |
| `fischer2018.2` | Untouched in the scan, but overlaps the ongoing score-two/global reconstruction research and offered less independent throughput. |

Questions explicitly excluded by the parent, including parked Didier2011.1 and
the earlier Tuffley, Steel, Wu, Fischer and Herbst routes, were not reopened.

## Primary-source literature check

1. **Scotland and Steel (2015).** Read the open full text and Discussion:
   [PMC4395848](https://pmc.ncbi.nlm.nih.gov/articles/PMC4395848/),
   [DOI](https://doi.org/10.1093/sysbio/syv008). Their binary mixture model,
   compatibility-graph method, and pairwise-independence extension are credited.
   The present two-anchor balance condition is an explicit additional hypothesis;
   this is not presented as every possible multistate signal family.
2. **Shutters, Vakati and Fernández-Baca (2013).**
   [DOI10.1186/1748-7188-8-11](https://doi.org/10.1186/1748-7188-8-11), Corollary1:
   compatibility of two characters is equivalent to an acyclic partition
   intersection graph. This is the standard phylogenetic representation bridge,
   not a new theorem claimed by this project.
3. **Meacham (1981).**
   [DOI10.1016/0025-5564(81)90002-X](https://doi.org/10.1016/0025-5564(81)90002-X).
   The multistate section fixes ordered character-state trees and observed
   frequencies. Its probability models and occupancy principles are credited;
   it is not the unordered uniform-column recovery statement proved here.
4. **Hoyal Cuthill (2015).**
   [DOI10.1016/j.jtbi.2014.10.033](https://doi.org/10.1016/j.jtbi.2014.10.033).
   Full-text inspection of its occupancy section shows that its calculation is
   relative to a fixed grouping of two specified taxa, with nonempty observed
   states. This is distinct from the arbitrary unordered-column graph and exact
   planted-family recovery result here. We do not claim the idea of using
   occupancy to study multistate compatibility as new.

Searches combined the terms multistate/random characters/compatibility,
partition-intersection graph/forest/probability, and the original paper title
with extension and recovery. Both search engines were used, including a primary
source verification pass. No source found in this check establishes the present
state-pair-count recovery theorem. That is the scope of the novelty claim.

## Development decisions

The first route used exact acyclic-support probabilities and spanning-tree
covers. Every forest in the complete bipartite state graph extends to a spanning
tree. This yields smaller constant prefactors using the classical number of
bipartite spanning trees. It also suggests sharp biased-noise exponents from
maximum-weight spanning trees. Those extensions were not developed into claimed
results or formal targets here: they would require a larger enumeration or
weighted-tree formal bridge without changing the uniform exponential base.

The adopted route is more directly implementable. The test accepts any observed
state-pair support of size at most `2r−1`. This necessary-condition graph contains
the true compatibility graph. Its false-edge probability is an elementary
occupancy count with fully internal constant `B_r = C(r²,2r−1)`. Two balanced
anchors provide a strict observable degree gap after noise-noise links and
anchor-noise links are excluded. No maximum-clique oracle and no multistate
perfect-phylogeny oracle is needed to identify the signal columns.

## What is established

- A uniform theorem for every alphabet size `r ≥ 2` and every jointly compatible
  indexed signal family containing the two stated anchors.
- A concrete observed-data algorithm that recovers the complete signal family
  and its unknown cardinality.
- Unique maximum sparse-pair clique, hence unique maximum compatible family
  under the planted compatibility hypothesis.
- The explicit finite failure bound
  `2 M B_r a_r^m + C(M,2) B_r b_r^n`, requiring only pairwise independence of
  uniform noise columns.
- Exact support-partition occupancy counts and finite lower/upper bounds with
  the same exponential base. The base for false links of the sparse-pair test is
  therefore sharp; the global recovery threshold is not claimed sharp.
- Concrete finite Lean statements and proofs for 16 Palomar targets. The main
  probability target is about the actual recovered graph-degree family, not an
  assumed success event. Finite probability laws have arbitrary real weights.

## What remains open

- The general multistate maximum-parsimony side of the original comparison.
- Recovery guarantees for arbitrary compatible signal families without balance
  or another separation hypothesis.
- Sharp global recovery thresholds, including regimes with noise-noise links.
- Efficient tree reconstruction from the recovered multistate family when `r`
  is part of the input; this work returns the characters, not a resolved tree.
- A separately reviewed weighted-noise and exact forest-prefactor extension.

These are scope boundaries, not placeholders in claimed proofs. No further
problem was opened after the completed recovery result; packaging and source
review took priority over optional extensions.

## Continuation: parked parsimony route

The [noise-comparison checkpoint](NOISE_COMPARISON_CHECKPOINT.md) records an
exact six-taxon, all-alphabet calculation and the missing growing-taxon step.
The route was timeboxed and parked; it adds no main-paper or Palomar claim.
The original question remains **Partial**.
