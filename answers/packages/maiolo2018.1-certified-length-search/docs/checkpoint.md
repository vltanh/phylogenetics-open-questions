# Statistical-alignment research checkpoint (2026-11-29)

No new theorem package or publication claim is made here. These attempts were timeboxed after source review so that the main run can publish stronger results.

## thorne1991.5: confidence sets of alignments

Thorne, Kishino and Felsenstein (1991), *An evolutionary model for maximum likelihood alignment of DNA sequences*, asks for a simple representation of a set containing the true alignment with 95% certainty, mentioning sequence graphs. The primary paper is available at https://pages.stat.wisc.edu/~larget/phylogeny/Thorne-Kishino-Felsenstein-JME-1991.pdf . The following primary later work already treats the most immediate approaches:

- Webb-Robertson et al. (2008), *Measuring Global Credibility with Application to Local Sequence Alignment*, DOI 10.1371/journal.pcbi.1000077, https://pmc.ncbi.nlm.nih.gov/articles/PMC2367447/ . Posterior-distance credibility radii.
- Newberg (2009), *Exact Calculation of Distributions on Integers, with Application to Sequence Alignment*, https://pmc.ncbi.nlm.nih.gov/articles/PMC2858568/ . Exact dynamic programming for posterior credibility radii.
- Herman et al. (2015), *Efficient representation of uncertainty in multiple sequence alignments using directed acyclic graphs*, DOI 10.1186/s12859-015-0516-1, https://pmc.ncbi.nlm.nih.gov/articles/PMC4395974/ . Graph representation of sampled alignments and recombined posterior support.

A generic posterior-radius or graph-envelope construction would therefore not be a credible new resolution. Frequentist coverage with unknown parameters differs from posterior credibility, but no substantive new efficient frequentist confidence-graph algorithm was established. No claim that all interpretations of the 1991 question are settled.

## chindelevitch2006.1: binary unit-cost Indel Parsimony

Source: Chindelevitch, Li, Blais, Blanchette, *On the inference of parsimonious indel evolutionary scenarios*, JBCB 4 (2006), 721-744, DOI 10.1142/S0219720006002168.

The original authors' accessible preprint is at:
https://www.researchgate.net/profile/Leonid-Chindelevitch/publication/6829384_ON_THE_INFERENCE_OF_PARSIMONIOUS_INDEL_EVOLUTIONARY_SCENARIOS/links/55fedc3b08aeba1d9f821e4b/ON-THE-INFERENCE-OF-PARSIMONIOUS-INDEL-EVOLUTIONARY-SCENARIOS.pdf

The original hardness proof uses a star and optional ancestral copies of internal interval endpoints. Resolving that star into a binary tree permits those optional states to change along new internal edges; a sound unit-cost equality gadget was not found. The familiar infinite-edge-cost construction proves only weighted binary hardness and does not answer the question.

Moutet, Rivals, Pardi (2025), *Algorithms to reconstruct past indels: The deletion-only parsimony problem*, DOI 10.1371/journal.pcbi.1012585, https://pmc.ncbi.nlm.nih.gov/articles/PMC12331173/ , explicitly still states the unit-cost bounded-degree problem is open in the Introduction and Discussion. Its deletion-only algorithm must not be presented as a new result.

## chindelevitch2006.2: approximation from the fractional relaxation

The original intended gate equations are

- U(ab,i) = [X(u,i)=a and X(v,i)=b],
- V(ab,i) = U(ab,i) or ((not U(11,i)) and V(ab,i-1)),
- W(ab,i) = V(ab,i) and not V(ab,i-1),

for ab in {01,10}, with V(ab,0)=0 and forced 1s at the sentinel columns. In the accessible December 2005 preprint, Table 1 PDF p.10 appears to have a sign typo in its final V inequality: the printed upper bound V<=U(ab)+U(11) disagrees with the gate equation, which requires V<=U(ab)+1-U(11). This is a statement about the inspected preprint, not a verified assertion about the final typeset journal article or source software.

A bounded exploratory numerical screen used the ordinary convex gate inequalities for the intended equations, preserving the other published constraints. An optional strengthening imposed connected 1-support at each column, by orienting the tree from a present leaf and requiring nonincreasing states away from that leaf. The screen found small nonintegrality, not an unbounded gap. No approximation bound was proved. These exploratory computations are not part of either submitted result or its verification evidence.

### Concrete small witness (not proposed as a new paper)

Tree: ((a,b),(c,d)), leaves a,b,c,d = 0,1,2,3; internal cherry nodes u,v = 4,5; root r = 6. Edges (r,u),(r,v),(u,a),(u,b),(v,c),(v,d). The five non-sentinel column masks are 2,3,4,8,7 (bits in leaf order):

| leaf | binary row |
| --- | --- |
| a | 01001 |
| b | 11001 |
| c | 00101 |
| d | 00010 |

Every row also has a leading and trailing 1 sentinel. Exact independent enumeration of all 2^15 internal arrays finds 192 connected feasible histories, integer optimum 5, and 18 optimizers. The solver finds fractional value 9/2, both with just source forced-1 constraints and with the stronger connectivity inequalities. A representative connected fractional ancestral assignment is u=01001, v=(0,1/2,1/2,1/2,1), r=(0,1/2,0,0,1). Full gate auxiliary values should be rationally certified before claiming a formal integrality-gap lower bound; the solver result alone is not a dual proof of LP optimality.

### Failed broad construction and why

Fractional V01=V10=1/2 can carry memory through many columns on edges whose endpoints are fractional. But if all observed columns have only one present leaf, the all-zero internal assignment gives an integer history of O(number of leaves) cost. More generally, avoiding repeated forced (1,1) anchors on the candidate costly edges often also permits the integer histories to combine all changes into a constant number of events. Thus persistent fractional memory is not itself an unbounded-gap proof. The bounded-degree complexity and the approximation factor for the intended relaxation both remain open in this attempt.
