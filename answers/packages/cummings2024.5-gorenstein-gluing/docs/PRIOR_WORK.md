# Prior work and novelty audit

Search date: 29 November 2026 (America/Chicago). Repository base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Original question

`questions.tsv` identifies `cummings2024.5` as the question following the restricted Gorenstein gluing proposition in:

Joseph Cummings, Benjamin Hollering, Christopher Manon, **Invariants for level-1 phylogenetic networks under the Cavender–Farris–Neyman model**, Advances in Applied Mathematics 153 (2024), 102633. [Published DOI](https://doi.org/10.1016/j.aam.2023.102633). [Open preprint](https://arxiv.org/abs/2102.03431), [PDF](https://arxiv.org/pdf/2102.03431).

The accessible v1 preprint numbers the relevant proposition 6.7 and places the discussion on PDF pages 27–28. The published catalogue citation uses Section 5 and Proposition 5.7. This numbering difference is recorded rather than silently conflated.

## What the source already proves

- Four- and five-sunlet coordinate rings have normal toric degenerations.
- They are normal, Cohen–Macaulay, and Gorenstein.
- The canonical generator has total degree six.
- Its port bidegree is `(3,3)` at every four-sunlet port and every ordinary five-sunlet port, and `(2,4)` at the five-sunlet reticulation-adjacent port.
- Matched canonical degrees give a sufficient Gorenstein gluing criterion.
- Codimension-zero toric fiber products preserve the required Hilbert functions and supply the normal/Cohen–Macaulay gluing.

The source explicitly does **not** infer non-Gorensteinness from the mismatch: it leaves that case for another argument. This draft supplies that missing necessity argument. No source theorem above is claimed as new.

## New claim

For every direct tree gluing of four/five sunlet blocks, with no standalone trivalent connector blocks, the original coordinate ring is Gorenstein if and only if the canonical port bidegrees match at every gluing edge. With a mismatch, the first canonical degree is seven and its dimension is exactly `2^(L−c)`, at least 32. A valid seven-leaf network answers the original unrestricted-preservation question negatively.

The same-degree first layer is counted by actual even binary port assignments. Hilbert reciprocity transfers that count from the normal toric degeneration to the original normal Cohen–Macaulay domain. A non-Gorenstein degeneration by itself would not suffice; that invalid inference is not used.

## Primary sources checked

1. **Cummings–Hollering–Manon (2024)**, above: complete original paper, especially the toric fiber-product results, explicit small-sunlet ideals, exponent matrix, canonical vector, and gluing discussion.
2. **Cummings–Gross–Hollering–Martin–Nometa**, *The Pfaffian Structure of CFN Phylogenetic Networks*, Journal of Mathematical Biology 92 (2026), article 21. [DOI](https://doi.org/10.1007/s00285-025-02330-w), [open manuscript](https://arxiv.org/html/2312.07450v2). It characterizes an affine patch and retains homogenization/saturation when recovering the projective ideal. It does not resolve this gluing criterion. We therefore did not relabel the homogeneous quadratic-generation or global Gorenstein questions as solved.
3. **Cox–Gross–Martin (2025)**, *Group-based phylogenetic models on 3-sunlet networks*. [DOI](https://doi.org/10.1007/s11538-025-01506-1). Odd-order dimension and chamber results; no canonical gluing classification.
4. **Gross–Krone–Martin (2024)**, *Dimensions of Level-1 Group-Based Phylogenetic Networks*. [DOI](https://doi.org/10.1007/s11538-024-01314-z). Dimension and fiber-product background; no necessity theorem for the exceptional five-sunlet port.
5. **Sullivant (2026)**, *Phylogenetic Network Models as Graphical Models*. [DOI](https://doi.org/10.1007/s11538-026-01695-3), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC13364925/). Already gives edge-cut upper and displayed-tree lower flattening-rank bounds, so those were not selected as purported new results.
6. **Sullivant (2007)**, *Toric fiber products*. [DOI](https://doi.org/10.1016/j.jalgebra.2006.10.004).
7. **Stanley (1978)**, *Hilbert functions of graded algebras*. [DOI](https://doi.org/10.1016/0001-8708(78)90045-2), Theorem 4.4, as cited in the source paper.

## Repository search

The coordinating audit checked the fresh main tree, its full 151-commit main history, 307 remote branch names, and all 286 PRs present at the audit snapshot. Exact searches covered `cummings2024`, `sunlet`, `canonical`, `Gorenstein`, `cox2024`, `gross2023`, and `casanellas2021`. No prior attempt on `cummings2024.5` or the canonical-degree gluing question was found. A path-length reconstruction package mentions sunlets but studies weighted metric reconstruction, not this algebraic problem. See `SELECTION_AUDIT.md` for the broader exclusion ledger.

## Web query log

Both available search engines were used. Queries included:

- `"sunlet" "Gorenstein" "reticulation"`
- `"sunlet" "canonical module" "gluing"`
- `"phylogenetic networks" "Gorenstein" "2025"`
- `"phylogenetic networks" "Gorenstein" "2026"`
- `"CFN" "sunlet" "Gorenstein" 2026`
- `"Proposition 5.7" "Cummings" Gorenstein`
- `"3-sunlet" "even order" dimension 2026`
- `"Phylogenetic Network Models as Graphical Models" flattening rank`

Search results did not expose an existing resolution of this gluing question. That is the basis for a **Claimed** research result, not a guarantee of exhaustive novelty or an assertion of publication.
