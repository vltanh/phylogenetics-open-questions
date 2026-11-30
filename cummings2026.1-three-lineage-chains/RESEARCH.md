# Research and source record

Status: **Partial**. Reviewed November 29, 2026 (user's local date).

## Source question

Cummings, Curiel, Currie, Kagy, Ranasinghe and Rhodes, *Identifiability of phylogenetic networks and quintet concordance factors*, arXiv:2608.03544v1, August 4, 2026. Section 4, p.14, excludes 2-cycles because chains make the topology family infinite. Section 5, p.22, explicitly leaves their analysis and the extension to more than five taxa for forthcoming work.

- Original paper: https://arxiv.org/abs/2608.03544
- Original PDF read in full where relevant, including model pp.3–4, recursion Section3, scope p.14, discussion p.22.
- Original implementation: https://github.com/jcu237/SymbolicCoalescentModel

## Prior results credited

- Allman, Baños, Garrote-Lopez and Rhodes, *Identifiability of Level-1 Species Networks from Gene Tree Quartets*, 2024, Lemma4: quartet-CF suppression of 2-cycles. https://doi.org/10.1007/s11538-024-01339-4
- Allman and coauthors' logDet work already studies two-lineage coalescence through arbitrary chains of 2-cycles; that is not claimed here as new. https://pmc.ncbi.nlm.nih.gov/articles/PMC9192096/
- Cummings et al.'s symbolic algorithm computes arbitrary n-tet CFs; a generic network-coalescent recursion is not claimed here as new.
- Kagy's author research page and Currie's author CV advertise quintet/2-cycle identifiability research, including a 2025 talk. Simple 2-cycle detectability is explicitly excluded as a novelty claim. https://brysonkagy.github.io/research/ and https://web.njit.edu/~bc479/webcv.html

## What this draft adds for the chosen question

The exact three-lineage rooted-history semigroup, all-chain products, stochastic half-inheritance image and constructive inverse, positive cancellation and open count ambiguity for every finite cycle count, and a sharp positive quintet witness that distinguishes cycle order with four entering lineages. The open overlap concerns every surrounding network to which the at-most-three-entering-lineage hypothesis applies; a specific context need not identify the two coordinates.

The coordinate formula and independence arguments are derived from the source's actual NMSC model. The seven-state matrix remembers the first merger; this avoids a loss of rooted-tree information that would invalidate a partition-only argument. The four-lineage boundary retains the balanced/caterpillar distinction and is independently checked on all fifteen unrooted quintet outcomes.

## Exclusions and unsuccessful directions

Repository PR inventory was screened before choosing the question, including all returned PRs through #251. No package for `cummings2026.1` or matching quintet/2-cycle analysis appeared. Existing quartet suppression, previous triangle parameterization, NANUQ error models and Yang/QS-Net work were excluded.

A numerical exploration of the full one-cycle stochastic image for arbitrary inheritance showed that a guessed symmetric lower envelope is false; no such envelope is claimed. That route was stopped. The half-inheritance image instead has an exact elementary inverse and is proved without optimization.

No full classification of arbitrary four- or five-lineage chains was obtained. The four-lineage counterexample proves that the commuting two-coordinate reduction cannot solve that remaining gate.

## Novelty limits

This was a bounded primary-source and repository search, not an exhaustive bibliographic priority certification. The authors explicitly announced forthcoming 2-cycle work, so specialist comparison with that work remains necessary. The draft is labeled Partial and prepared for review, not represented as a peer-reviewed or externally accepted resolution.
