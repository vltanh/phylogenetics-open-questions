# Proof and verification scope

Semple and Simpson's cover uses embedded rooted trees on all taxa, with the original root retained and a unary root stem permitted. Their two-tree criterion applies to stack-free networks and their source-arc threshold applies to sink-visible networks. [Source, Section 2](https://doi.org/10.1007/s11538-018-0463-x)

| Lean declaration | Scope |
|---|---|
| `mask_covers_exact` | Inclusion-exclusion over the allowed arcs counts ordered mask tuples whose union contains all required arcs. |
| `local_count_criterion` | The local count is positive exactly when a tuple of the pruned switching masks covers every reticulation arc. |
| `embedding_incoming_unique`, `cover_needs_two_at_reticulation` | Any embedding contains at most one incoming arc at a used vertex. A full cover needs distinct embeddings for two incoming arcs at a reticulation. |

The manuscript derives the pruned-switching set system from the topology, proves that a mask cover extends to all arcs and composes the local covers over bridges. It also proves sharpness of the level bound, the runtime analysis, and the single-destination characterization by Dilworth's theorem.

The checker reconstructs the examples of Semple and Simpson, compares the solver to an independent raw arc-subset oracle on small networks, checks each returned embedding and union, and exercises matching and the sharp families. [Set-cover identity, Lemma 3](https://doi.org/10.1137/070683933) · [Dilworth's theorem](https://doi.org/10.2307/1969503)
