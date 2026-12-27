# Source and prior-work audit

- Yi Wang and Kuo-Bin Li ask for a local objective that can protect
  well-aligned regions in § 4, p. 252. Equation (1), p. 246, weights each
  library-supported correspondence by its pair identity and divides the
  sum by total weight times the full alignment length. Figure 2 and
  § 2.6, pp. 247–248, give a common gap-block relocation on a set of rows
  that need not be consecutive. Eligibility includes a radius measured
  in residues. Section 2.5 describes trailing all-gap removal.
  [EGMA article](https://doi.org/10.1142/S021972000500103X)
- The original authors' AIMSA paper, §§ 2.2–2.5, pp. 143–145, uses the same
  full-width objective, plus a local COFFEE score, sliding threshold
  criterion and buffering zones that isolate well-aligned regions. The
  example in Fig. 3 depends on the mismatch threshold. This already
  implements a heuristic freeze. The draft establishes what can be
  safely rejected under the scoring function for a specified family of
  boundary-crossing gap-block rotations.
  [AIMSA article](https://doi.org/10.1016/j.compbiolchem.2004.02.001)
- Thompson, Thierry and Poch's RASCAL, pp. 1155–1161, scores regions and
  restricts corrections to the less reliable ones. The original COFFEE
  paper, Eqs. (1)–(2), uses library consistency and pairwise projection
  lengths. These are precedents for coherence scores and regional
  refinement. The present cuts certify the full-width EGMA objective
  on row subsets rather than treating a local score as a certificate.
  [RASCAL article](https://doi.org/10.1093/bioinformatics/btg133) and
  [COFFEE article](https://doi.org/10.1093/bioinformatics/14.5.407)
- Kolmogorov and Zabih's Theorem 4.1 identifies regular binary pair
  energies with graph-representable ones. For EGMA's signed pair
  coefficient this is exactly the nonpositive sum condition before row
  complementation. The manuscript checks the signs, proves the parity
  criterion, and describes the upper cap and the explicit flow
  threshold. [Graph-cut article](https://doi.org/10.1109/TPAMI.2004.1262177)
- Stable-ID and all-state repository searches for EGMA, well-aligned
  regions, refinement and score certificates located related results.
  PR #1455 gives exact cache updates and pair interactions between
  already proposed EGMA gap moves. Its Max Cut reduction covers the
  difficult common-geometry special case. PR #432 studies escapes
  under a different metric objective. PR #947 certifies global affine
  alignment scores under an all-row cut plan and PR #944 concerns
  low-scoring terminal trimming marks. This package concerns certifying
  retention of existing library matches before enumerating the
  participating rows of EGMA rotations.
  [#1455](https://github.com/vltanh/phylogenetics-open-questions/pull/1455),
  [#432](https://github.com/vltanh/phylogenetics-open-questions/pull/432),
  [#947](https://github.com/vltanh/phylogenetics-open-questions/pull/947)
  and [#944](https://github.com/vltanh/phylogenetics-open-questions/pull/944)
