# Prior-work and novelty audit

**Question ID:** `king2003.1`.
Source record: King, Zhang and Zhou, *On the Complexity of Distance-based
Evolutionary Tree Reconstruction* (SODA 2003), DOI 10.1145/644108.644179.
Its Section 2 defines leaf-centered `(tau,delta)`-covers, covering
at least `delta*n` leaves; it proves basic cover-number inequalities
and asks for the cover size of typical evolutionary trees.

## Repository audit (2026-11-30)

- Exact-ID PR search `king2003.1`: **no matching PR**.
- Exact-ID code search and `king2003-1` branch-name search: **none**.
- A branch for `king2003.2` and a Claimed PR on bounded-distance
  reconstruction were found. Its problem is different; no code or argument
  from that PR is reused here.
- Search keywords: leaf-distance cover, cover number, minimum
  dominating, radius cover, cherry cover. Neighboring work on ADCL
  selection and leaf-power algorithms is related but does not address
  this catalogue question directly.

## Literature

1. King, Zhang & Zhou (2003), original cover definition and query bounds.
   DOI:10.1145/644108.644179.
2. McKenzie & Steel (2000), *Distributions of cherries for two models of
   trees*, Mathematical Biosciences 164:81-92,
   DOI:10.1016/S0025-5564(99)00060-7.
   **Already in literature:** rooted Yule cherry mean, variance, CLT and
   classical uniform-model cherry laws. These are credited inputs.
3. Hendy & Penny (1982) and Choi et al. (2020), exact unrooted PDA
   cherry distribution / moment formula. Credited.
4. On graph powers for leaf-labeled trees, J. Algorithms 42 (2002),
   DOI:10.1006/jagm.2001.1195; leaf-distance threshold graphs
   and domination are well-established topics. **No novelty claim**
   for polynomial-time existence in generic tree domination.
5. Matsen and collaborators (2013), *Minimizing the Average Distance to a
   Closest Leaf in a Phylogenetic Tree*,
   doi:10.1371/journal.pone.0075708. The *sum of distances* objective
   differs from the *minimum number of leaf centers covering every leaf*.

## Exact scope

Claimed new here: explicit two-boundary DP with correctness proof,
state count and optimum-cover counting; elementary exact
partial-cover formula and number of optimum center sets at cherry-scale;
exact transfer of known cherry laws to cover-size distributions,
including root-suppressed Yule correction.

The published literature was searched by exact title/ID and relevant
terms, but this is **not** a comprehensive publication priority
certificate. Larger-radius typical cover distributions and broad
evolutionary branch-length models remain open. Catalogue status Partial.
