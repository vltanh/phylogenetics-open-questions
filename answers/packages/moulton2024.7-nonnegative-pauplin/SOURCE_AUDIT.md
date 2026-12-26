# Source and novelty audit

Original audit: 29 November 2026; source, repository and primary-literature review refreshed on 1 December 2026. Selected catalogue ID: `moulton2024.7`.

## Primary source and exact question

Moulton, Spillner and Wicke, *Phylogenetic Diversity Indices from an Affine and Projective Viewpoint*, Bulletin of Mathematical Biology 86 (2024), 103.

- Publisher full text: https://link.springer.com/article/10.1007/s11538-024-01332-x
- Author manuscript: https://ueaeprints.uea.ac.uk/id/eprint/95722/1/pd_indices_R2.pdf
- Preprint record: https://arxiv.org/abs/2403.15842
- Section 7 defines `M`, right inverses `R`, and the original double-sum coefficient matrix. Lemma 7.1 gives completeness. Theorem 7.2 treats full circular systems. Examples following it show that arbitrary column restriction of the full inverse does not preserve coefficient nonnegativity.
- Section 8 asks whether non-full circular systems admitting a nonnegative right-inverse index can be characterized, and asks for the parameter count of the coefficient matrix. This directory addresses both meanings of the latter: the full affine image and its nonnegative subset.

The integration review directly read the cached publisher PDF, including the nonempty split-system convention in Section 5, the literal coefficient formula and right-inverse examples in Section 7, and both questions in Section 8. PDF SHA-256: `557b35e41d2dcd7c97ce06d0f971bd9c34e0accb4627d1e759b5eca277524da6`. The label model, factors of one half and both parameter counts match the source. The square/full circular inverse is credited by that paper to Chepoi and Fichet, *A note on circular decomposable metrics*, Geometriae Dedicata 69 (1998), 237–240. We reprove the required elementary interval identity and do not claim that extraction formula as new.

## Search scope and results

The original primary-source search was refreshed during integration, including the publisher text, arXiv record, author publication listings, and the adjacent 2026 BME primary abstract. Queries included:

- `"Phylogenetic Diversity Indices from an Affine and Projective Viewpoint"`
- `"Pauplin" "right inverse" circular split system`
- `"generalized Pauplin" "non-negative"`
- `"Phylogenetic Diversity Indices" "parameters" Moulton Spillner Wicke 2025 2026`
- `"nonnegative" "Pauplin" "circular" 2025 2026`
- `"generalized Pauplin indices" circular split systems parameters`

These searches returned the original paper and its mirrors, older Pauplin/tree-length work, and adjacent BME work. No retrieved primary source answered the selected circular subsystem existence and full/nonnegative parameter-count question. This is a bounded literature search, not a certification of publication priority or exhaustive citation coverage.

Adjacent recent result checked: Chindelevitch, Penn and Bhatt, *A Compact Weight-Space Integer Programming Formulation for Balanced Minimum Evolution*, arXiv:2610.23947, https://arxiv.org/abs/2610.23947. Its indexed primary arXiv abstract concerns tree weight vectors, cut/Kraft/entropy constraints, and BME optimization. Direct arXiv full-text retrieval was unavailable. It supplies no observed answer to this question; its broader cut-weight context is consistent with treating the linear-algebra/LP ingredients as classical.

Older relevant primary text checked in search: Wicke and Steel, *Combinatorial properties of phylogenetic diversity indices*, Section 5.2, https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/wicke.pdf. This studies the tree Pauplin representation; the generalized right-inverse circular-system question was posed in the 2024 paper.

## Fidelity and claim limits

The index is the source paper's index, not a substitute diversity objective. `sourceIndex_eq` relates its original nested formula to the compressed `B(R 1)` definition. The circular model uses every interval avoiding the final taxon, with a distinct interval per split; the right inverse and cycle cut identities are proved explicitly.

The rank-one lift and rank-nullity calculations are elementary. The claim is the complete application to the selected problem, not a new theorem about general right inverses or polyhedral faces. No biological quality claim is made. The separate maximum-sized noncircular question `moulton2024.8` is not answered or imported here.

The unrestricted affine dimension and nonnegative affine dimension are distinct quantities. The paper proves both. A merely positive example would not settle the parameter-count request; the forced-zero formula does.

## Repository audit

See `REPOSITORY_AUDIT.md` for the fresh main snapshot, all 307 remote heads and all-state PR searches. No existing work on `.7` was found at selection. No other question directory or catalogue row is modified by this contribution.

## Integration verification

The current canonical catalogue contains only this draft for `moulton2024.7`; no duplicate complete answer or later primary literature resolution was found in the bounded refreshed screen. The result remains Claimed. All 32 original theorem/lemma headers and mathematical definitions are retained. The pinned build, target audits, both Comparator kernels and the enforcing complete audit of 284 declarations pass. The copied definitions remain fixed context; their erroneous registration as definition-synthesis holes was corrected. The exact rational suite was rerun and reproduces 120 systems, 219 prescribed row-sum lifts and 70 counted nonnegative-face calculations with primal/dual certificates.
