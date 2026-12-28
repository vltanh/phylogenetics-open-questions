# Result status: Claimed

Catalogue question `collienne2021-discrete.2` asks whether arbitrary DCT_m distances can be computed faster than the O(mn) FindPath+ algorithm. The source is Collienne et al. (2021), Sections 4.3 and 5, [DOI](https://doi.org/10.1007/s00285-021-01685-0).

The proposed complete answer computes the exact distance for every valid pair in O(n²) word operations and O(n) working words, with O(log(m+1)+log(n+1))-bit words. An optional shortest-path certificate has at most 2(n−1)² blocks. This improves the height dependence, while matching quadratic order when m is proportional to n.

The pinned project builds; all 111 original targets pass independent Lean and NanoDa comparison. Enforcing audits cover 589 library and 583 standalone replay declarations with only standard axioms. All original theorem statements and the shared definitions are preserved.

The published FindPath+ shortestness and prefix invariant remain explicit background. Instruction-level complexity, script identification and Python refinement are manuscript arguments. Collienne’s 2021 thesis p.78 already suggests combining consecutive length moves; the stable whole-gap formula and uniform operation bound extend that observation. No complete published resolution of the precise uniform bound was located in the reviewed sources. This unpublished result remains Claimed. No human endorsement or Palomar submission is claimed.
