# Parametric alignment with a full protein score matrix

`waterman1992.4` · [Waterman, Eggert and Lander, p. 6093](https://doi.org/10.1073/pnas.89.13.6090) · [Catalogue question](../../../questions/waterman1992.4.json)

The protein example takes slices through an offset of PAM250 and gap charges. The broader question concerns independently variable entries of a symmetric score matrix.

## Finding a cell without listing the diagram

Mark each edge appearing on an optimal local alignment. The [draft](../../../answers/packages/waterman1992.4-many-local-alignment-regions/docs/paper.pdf) characterizes these labels by constraints on the incident edges and one potential per vertex. For a proposed label, linear feasibility tests for scores giving exactly those optimal paths. With the labels left free, Boolean and linear constraints allow searches across the whole parameter space, including ties.

## Why output size matters

At length 381 the construction gives at least $2^{190}$ full-dimensional regions with different unique optimal summaries. Allowing ties gives at least $3^{190}$ distinct sets of optimal paths. Full enumeration can therefore be prohibitively expensive even though the implicit diagram is linear in the size of the alignment graph.

[Formal proof and examples](../../../answers/packages/waterman1992.4-many-local-alignment-regions/README.md) · [Scope](../../../relationships/waterman1992.4--answer--waterman1992.4-many-local-alignment-regions.json)
