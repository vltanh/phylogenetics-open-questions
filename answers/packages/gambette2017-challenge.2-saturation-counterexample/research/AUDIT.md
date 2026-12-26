# Selection, model, repository and literature audit

Date: November 30, 2026. Catalogue: theoretical, Combinatorial reconstruction.
Question id: **gambette2017-challenge.2**.

## The original open problem

P. Gambette, K. T. Huber and S. Kelk (2017), *On the challenge of reconstructing level-1 phylogenetic networks from triplets and clusters*, J. Math. Biol. 74, 1729–1751, DOI https://doi.org/10.1007/s00285-016-1068-3, Section 8: whether the sufficient *saturated + 4-outwards* condition characterizes the networks **L1(X)-defined by their own triplet or softwired cluster systems**. The source gives sufficiency in Theorem 6.3 and proves 4-outwards necessary. Saturation necessity is posed as an open question. Level-1 class excludes 3-cycles and uses rooted binary networks. L1-defined means that inclusion of the target triplet set forces isomorphism among all networks in L1(X).

The negative answer proposed in this draft is a single five-leaf non-saturated network that is nevertheless L1-defined. It does **not** provide a complete positive replacement characterization of all defining networks. The paper proves the small counterexample in the exact original model; it does not change definitions or use equality-only comparison.

## Repository overlap search

- Before selecting this question, searched PR titles and bodies in all states for `gambette2017-challenge.2`, `saturation necessary`, `saturated 4-outwards`, and `triplet set defines`, plus default-branch code for the exact id and `4-outwards`.
- The exact-ID PR search returned one broad text match, **PR #194, `gambette2017-uprooted.1`**, whose actual content concerns *unrooted split multiset multiplicities* and is a distinct question. Its entire PR body was inspected.
- Default-branch code search for the exact id and `4-outwards` found no attempt.
- **Prior screening disclosed:** PR #347's `research/parked-routes.md` discusses `gambette2017-challenge.2` as a conjectural possible counterexample route and explicitly records that *no proof was established*. It was not a substantive proof attempt; this result develops a fresh complete five-taxon certificate. That earlier screening is credited rather than claiming this identifier was never considered.
- The target is ten years old and broad; a concrete negative classification claim is of direct relevance. Nearby 2017 split and triplet problems already having substantive PRs were excluded.

These searches establish bounded coverage, not a guarantee about all remote commits, inaccessible branches or unpublished literature. The final PR query should be refreshed before submitting a paper to a journal.

## Subsequent literature search

Web searches included the literal `saturated 4-outwards`, `saturation necessary level-1 triplets`, `non-saturated uniquely determined level-1`, and variants. No later primary paper was located that specifically gave this five-leaf counterexample or the sharp defining number. This is *negative search evidence*, not a novelty or publication-priority guarantee. Related work on 2018 qnets uses **saturation of a quarnet system**, which is a different notion; do not confuse it with *network* saturation here.

## Mathematical source fidelity

- The non-saturated vertex is the cherry-parent q, incident to 3 cut arcs (q->0, q->1, u->q).
- The unique undirected gall has length five and four outgoing cut arcs; the example is 4-outwards.
- The five defining triplets are a **subset of the 15 displayed triplets**.
- `S ⊆ R(M)` is tested for all competing 5-leaf rooted binary level-1 networks, not only one-gall competitors, and comparison is label-preserving isomorphism.
- The proof reduces to **24 four-leaf gall patterns with side leaves on both arms and 10 possible taxon-1 attachments** using published gall count and elementary deletion properties.
- Five explicit opponent networks establish minimality by pairwise-disjoint omitted triplet sets. Their union has 11 of the target's 15 triplets, **not 15**; 11 is sufficient because disjointness is the needed property.
- Cluster corollary uses source's established implication from softwired cluster inclusion to displayed-triplet inclusion. No claim about arbitrary rooted networks with triangles is made.

## Independent finite evidence

Undeduplicated initial network enumeration: 105 rooted trees; 3,300 one-reticulation; 4,320 two-reticulation generated candidates (sum 7,725), split across starting-tree ranges 0:35, 35:70 and 70:105. The core 24-pattern and 10-attachment checks and the five explicit lower bound networks are rerunnable in `checks/verify.py`. Additional independent path-embedding vs reticulation-switching comparisons were performed on 92 valid networks and agreed. The witness list and exact signatures are checked directly, not trusted as printed bitmasks.

## Publication/review caveat

The paper offers a mathematical proof, backed by exact finite certificates; the five finite Lean targets have been built and axiom-audited. Specialist review and author endorsement remain pending. The Lean source formalizes only five *fixed finite certificate* statements, not the generic graph-classification implications. Any claim that the entire open question is now Lean-verified would be incorrect.
