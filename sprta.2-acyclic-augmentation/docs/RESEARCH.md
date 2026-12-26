# Audit and disposition — 29 November 2026

## Original question

`sprta.2` asks for a network based on the maximum-likelihood backbone and additional
supported SPR placements, to summarize many possible trees. Source: De Maio,
Ly-Trong, Martin, Minh, Goldman, *Assessing phylogenetic confidence at pandemic
scales*, Nature 647 (2025), 472–478, Discussion, p. 478.
DOI: https://doi.org/10.1038/s41586-025-09567-x.

**Disposition: Partial.** Existing output already provides alternative-placement
metadata. This draft contributes an exact fixed-point compatibility/optimization
formulation and a free-order pendant construction, not a new generic network
exporter or a calibrated tree posterior.

## Repository exclusion check

The investigation started from main commit
`0960bcc7` of `vltanh/phylogenetics-open-questions`. Searches covered file paths,
drafts.tsv, non-catalogue text, and commit messages for `sprta`, `SPRTA`,
`unrooted SPR`, `maximum acyclic`, `feedback arc`, and backbone augmentation.
No prior directory or result for the SPRTA questions was found. The coordinating
agent also checked all 286 PR bodies and remote branches and found no
Incremental reconstruction question already approached.

The existing `patro2012.1-minimum-flips` directory uses feedback arc sets for a
different ancestral-interaction-history problem. That technique is not novel
here and does not answer the proposed placement-network formulation.

## Literature checked

| Source | What already exists | Relationship to this draft |
| --- | --- | --- |
| De Maio et al., SPRTA (2025), DOI above | Placement support and a network-summary direction; two-sided unrooted recipe is already explicitly described | Motivation, not a new unrooted-normalization claim |
| MAPLE repository README, https://github.com/NicolaDM/MAPLE | Alternative-placement output already described as interpretable as a phylogenetic network | We do not claim to invent such output |
| IQ-TREE 3 (2026), https://doi.org/10.1093/molbev/msag117; official command reference https://iqtree.github.io/doc/Command-Reference | Existing SPRTA implementation through CMAPLE | Implementation availability does not by itself imply a globally acyclic alternative-arc union |
| Francis and Steel (2015), https://doi.org/10.1093/sysbio/syv037 | Tree-based networks obtained through acyclic additions between subdivided tree arcs; recognition of tree-based networks | Foundational network model, credited |
| Cao, Zhu, Nakhleh (2019), https://doi.org/10.4230/LIPIcs.WABI.2019.21 | Empirical tree-to-network augmentation under MDC and pseudolikelihood | Different optimization input/objective, not a fixed-weight proposal retention theorem |
| van Iersel, Moulton, de Swart, Wu (2017), https://doi.org/10.1007/s11538-017-0275-4, Theorem 6 | NP-complete maximum compatible binet subset via tournament feedback arc set | Close methodological prior; not the same fixed-backbone prescribed-port terminal-SPR problem |
| Karp (1972), https://doi.org/10.1007/978-1-4684-2001-2_9 | Feedback arc/node set complexity | External classical premise; not re-proved or assumed as an axiom in Lean |

Searches included `SPRTA unrooted`, `SPRTA network cycles`, `SPRTA normalization`,
`phylogenetic maximum acyclic subgraph`, `phylogenetic network feedback arc`,
`tree-based network acyclic weight`, `phylogenetic alternative placements cycle`,
and fixed-backbone augmentation variants, using both search systems and primary
papers/software documentation. The CMAPLE source was inspected for SPRTA and
unrooted support. No source found states this exact fixed-versus-free formulation;
priority remains unconfirmed beyond this audit.

## Why the scope matters

A directed cycle in a union of fixed arcs need not mean the corresponding
branch-level alternatives cannot coexist in some other network. For pendant
stems, freely ordering outgoing ports before incoming ports always gives a
linear-size binary tree-based network containing every proposal. The hardness
result is explicitly restricted to immutable points/order.

The proposals and weights are input. The draft does not prove that arbitrary
hard instances arise as likelihood scores from one alignment. It also does not
identify product proposal weights with the likelihood or posterior of a joint
tree, and does not claim distinct selections have distinct displayed trees.

## Lean and computational audit

The graph proof explicitly models zero-length walks and forbids nonempty closed
walks. It does not define acyclicity as the existence of a ranking or assume a
path/rank correspondence. Main implementation declarations contain no `sorry`,
`admit`, or additional `axiom`. Challenge placeholders are intentional and are
kept separate from the Solution build. Compilation, axiom output, and Comparator
have not been run and are not claimed successful.

The coordinating task's independent reviewer checked the interaction proof,
line-digraph/port reduction, and Python solver. Binary scaffold translation and
suppression, generic complexity, and runtime conclusions remain manuscript
arguments; source metadata identifies that boundary. The independent Python
checker constructs connected binary graphs, rather than only the formal port
chains, and compares exact retention with exhaustive search.
