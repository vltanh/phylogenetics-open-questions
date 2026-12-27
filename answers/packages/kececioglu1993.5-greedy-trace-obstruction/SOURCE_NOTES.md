# Primary-source and scope notes

## Target

- Exact catalogue ID: `kececioglu1993.5`.
- Original: John D. Kececioglu, *The Maximum Weight Trace Problem in Multiple Sequence Alignment*, CPM 1993, LNCS 684, pp. 106–119, [DOI](https://doi.org/10.1007/BFb0029800).
- Accessible [author PDF](https://www2.cs.arizona.edu/~kece/Research/papers/K93a.pdf).
- Catalogue location: Section 6, p. 118. The question includes both the Section 4.2 heuristic and a possible simple variant. This directory addresses the specified rule and keeps the catalogue status partial.

## Exact algorithm boundary

Section 4.2, p. 116, describes the heuristic using these short phrases:

> every character is free

> select that column that has the minimum cut weight

> least immediate trace weight

These are the only verbatim source excerpts reproduced here. The surrounding argument computes candidates for the connected frontier components and selects the smallest-loss candidate in the source supercomponent. “Free” is the heuristic's relaxation of in/out branching constraints; it is not a claim that sequence positions intrinsically prevent such constraints in the exact search.

Figure 5, p. 115, describes the cut graph: edges from frontier characters to future characters contribute to the sink boundary. Footnote 5 on p. 114 makes the graph partition nontrivial. A legal alignment column must also contain at least one real character, so an empty-column cut using an isolated auxiliary source is not an advancing step.

In every forced state of the construction, the singleton clique and the even-index edges to `Y₀` form one connected frontier component. There is consequently only one supercomponent to choose. The only future character is `Y₁`, and the cut can output any nonempty subset of the frontier. In particular the cut isolating `Xₖ` is admissible. The formal model minimizes over exactly these columns.

A fixed-terminal minimum cut that forces `Y₀` on the output side would exclude that choice. It is a distinct variant, outside this result. Confusing those two cut problems would invalidate the proposed obstruction; the distinction was checked against the source independently by another agent.

## Corroborating primary description

Janosch Fauster, *Ein metaheuristischer Lösungsansatz für das Multiple Sequence Alignment Problem*, diploma thesis, TU Wien, 24 February 2004, [PDF](https://www.ac.tuwien.ac.at/files/pub/fauster_03.pdf), Section 4.1, pp. 36–37. Its algorithm description contracts nonfrontier vertices into a sink and computes a global minimum cut. This corroborates the unrestricted frontier-subset interpretation; it is not used as an assumption in any Lean theorem.

## Input model

The original source distinguishes general alignment graphs from pairwise alignment graphs. Here each sequence pair has one edge, so its two-sequence matching is automatically order compatible. The weights are arbitrary permitted nonnegative graph weights. No claim is made that this family arises from one fixed substitution matrix or one fixed metric on a biological alphabet.

## What is and is not established

- Established by the paper's elementary argument: a quadratic approximation-factor obstruction for the stated minimum-immediate-loss rule, unique forced choices, bounded weight ratio, and sequence length at most two.
- Encoded in the Lean draft: the complete finite column theorem, existence of greedy runs, and all numerical bounds.
- Prose boundary: identifying this column rule with the source algorithm's special case and interpreting the score definitions as the specified graph's trace score.
- Not established: hardness of approximating optimal maximum weight trace, failure of every simple variant, biological-scoring realization, or bibliographic priority.

Primary-source reading and finite checks were completed on 29 November 2026. Source authors were not contacted. Compilation, independent human mathematical review, and a dedicated novelty search remain pending.
