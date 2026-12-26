# Research and scope audit

## Selection

The primary catalog row is `byrka2010.1`, from *Worst-case optimal approximation algorithms for maximizing triplet consistency within phylogenetic networks* (2010). The related `vaniersel2009.7` asks for the optimal universal level-2 triplet-coverage fraction. This package uses one directory for the primary question and does not separately claim the related row.

The question was selected as a long-standing problem where an exact algorithm or a broad structural reduction could have more value than a minor change to an existing numerical bound. The source's 0.61 construction was inspected before developing the result. A preliminary optimization within that same construction was not pursued as the deliverable; no new numerical lower-bound claim is made.

The parent's current question/PR inventory excluded work already claimed in earlier rounds. The root catalogues were not edited by this agent.

## Primary sources reviewed

1. Byrka, Gawrychowski, Huber and Kelk, *Worst-case optimal approximation algorithms for maximizing triplet consistency within phylogenetic networks*. Journal of Discrete Algorithms 8(1), 65–75 (2010), [DOI](https://doi.org/10.1016/j.jda.2009.01.004), [author preprint](https://arxiv.org/abs/0710.3258). Reviewed definitions, the full-set relabelling result, exact level-1 recurrence, the level-2 generator construction and its proof appendix, and the stated remaining optimal-topology question.
2. Van Iersel, Keijsper, Kelk, Stougie, Hagen and Boekhout, *Constructing level-2 phylogenetic networks from triplets*. IEEE/ACM TCBB 6(4), 667–681 (2009), [DOI](https://doi.org/10.1109/TCBB.2009.22), [earlier four-author preprint](https://arxiv.org/abs/0707.2890). Reviewed the generator definition, leaf-hanging construction, parallel-arc occupancy condition, simple-network characterization and enumeration of the four level-2 cores. The manuscript explicitly identifies the preprint as the source of its lemma numbering.

Targeted searches covered the paper title, “full triplet set” with level 2, the 0.61 bound, generator optimization and subsequent triplet-consistency work. No explicit later exact full-set optimizer was located. This is a targeted literature audit, not a publication-priority guarantee.

## What is established

- A complete compositional count for arbitrary attachment sizes and arbitrarily long side chains in the generator representation.
- Separation of each edge side into a child-excess sum and one integer-weighted size-pair moment.
- An exact side dynamic program with attainment and reconstruction.
- A finite, strictly decreasing recursive optimizer at every leaf count.
- A polynomial bound for every fixed level; O(N⁸) arithmetic operations and O(N²) words for all level-2 optima through N.
- Literal five-generator coefficient probes and an executable level-1/2 implementation.
- Independent checks of actual reconstructed graphs, exhaustive small uncompressed constructions and the known exact level-1 recurrence.

The parent independently reviewed the draft's mathematical graph allocation, root recurrence, occupancy conditions, strict size ordering, coefficient separation and complexity count. A separate network-HMM agent independently reviewed the complete Lean proof bodies and numbered-statement alignment. One explicit congruence step was added before an arithmetic tactic; no remaining concrete blocker was found. The Lean sources remain uncompiled drafts.

## What remains open

This is a **partial answer to the original structural/asymptotic question**: finite-size optimization is handled algorithmically, but a closed structural characterization of all optimal topologies and the exact limiting universal fraction remain open. The fixed-level polynomial has a high exponent; a substantially faster exact implementation or a simpler normal form would strengthen the result.

The package does not solve exact consistency optimization for an arbitrary labelled or weighted triplet set. Applying the existing relabelling theorem supplies the best universal guarantee at each size, not that stronger input-specific optimum.

## Formal boundary

The five numbered manuscript statements have 22 independent Lean targets. Their definitions and proof arguments match the source files. The new allocation count, side separation, recurrence, recursive optimality, finite-state bounds and finite probe certificates are included.

The standard graph-to-generator decomposition is credited background. The general interpretation of graph triplets by the stated allocation categories is explained in the manuscript and tested on literal graphs. Neither is claimed to have been formalized for an arbitrary Lean graph category, and neither is inserted as an axiom. Python is not extracted code.

There are no proof holes or custom axioms in the library or Solution. Challenge holes are intentional. Compilation, kernel axiom extraction, Comparator, NanoDa and external submission have not been performed. The source and schema checks are recorded separately from those unperformed steps.
