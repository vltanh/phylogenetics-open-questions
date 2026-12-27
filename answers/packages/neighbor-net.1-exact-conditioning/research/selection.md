# Selection and prior-work audit

Audit date: November 29, 2026 (America/Chicago). Base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The repository catalogue has 317 theoretical rows in the exact family **Combinatorial reconstruction**.
The initial audit examined 308 remote refs, all reachable history paths, and all 286 pull requests
then present (including closed PRs and full PR bodies). Named directories alone were insufficient:
Willson 2006/2012 and several triplet topics had extensive branch-only work.

Commands included `git ls-tree` for all refs; `git log --all --name-only`; exact-question and
topic searches in historical Markdown, TeX and Lean; and comparisons with `questions.tsv` and
`drafts.tsv`. The reference layout was `fischer2025-perfect.3-fixing-taxon-extremum`.

## Decision

| Track | Finding | Decision |
|---|---|---|
| `gusfield2004-optimal.1` | No prior directory/history/PR approach found. List-input algorithms already answer the positive part; a connected sparse entry-query obstruction clarifies the source's ambiguous size model. | Separate question directory and PR; priority 1 for complete narrow result. |
| `neighbor-net.1` | Prior **screening**, but no spectral attempt. Faster weighting algorithms already published; 2023 §4.1.3 explicitly lacks exact conditioning. | Priority 2: exact remaining spectral theorem and rational certificates; original programme Partial. |
| `gusfield2004-optimal.4` | Unknown-root galled-tree reconstruction already answered in the 2005 journal literature. | Do not present as a new open result. |
| `willson2006.1`, `willson2012.1` | Existing historical directories and substantive work. | Excluded. |
| `vaniersel2011.6`, related triplet reflection | Fixed-level reflection has published algorithms; no credible unrestricted proof/hardness closure found in this bounded pass. | Parked with scope recorded; no weak substitute theorem. |
| `willson2008.*`, `phipps2012.*` | Original-source access incomplete in this pass. | Parked without a novelty claim. |
| `hendriksen2019.2`–`.4` | Sources inspected; no complete new graftability or reticulation-bound proof found. | Parked; no speculative PR. |

The detailed [stopping records](parked-routes.md) preserve what was established,
which primary models were inaccessible, and the remaining mathematical obstacles.

## Prior repository screening, disclosed explicitly

Commit `77934367f5df72bffc2937bcc0d32a5c7937fb1c`, file `NETWORK_ESTIMATION_ROUND3.md`,
has a stopped-route entry for `neighbor-net.1`. It cites the 2023 faster matrix operations and
NNLS algorithms and explicitly makes no new claim. This is **not** an untouched question ID.
The present proof addresses a distinct remaining analytical question from that same 2023 paper.
No previous compound-matrix, Fourier-spectrum or exact-conditioning derivation was found.

## Primary literature checked

1. Bryant and Moulton (2004), *Neighbor-Net: An Agglomerative Method for the Construction of Phylogenetic Networks*,
   [doi:10.1093/molbev/msh018](https://doi.org/10.1093/molbev/msh018), discussion p. 263 and split-weighting setup.
2. Bryant and Huson (2023), *NeighborNet: improved algorithms and implementation*,
   [doi:10.3389/fbinf.2023.1178600](https://doi.org/10.3389/fbinf.2023.1178600), §§4.1.1–4.1.3 and 7.3.
   This provides the current matrix problem, known inverse/products, and the explicit missing exact condition formula.
3. Chepoi and Fichet (1998), *A Note on Circular Decomposable Metrics*,
   [doi:10.1023/A:1004907919611](https://doi.org/10.1023/A:1004907919611).
4. Moulton, Spillner and Wicke (2024), *Phylogenetic Diversity Indices from an Affine and Projective Viewpoint*,
   [doi:10.1007/s11538-024-01332-x](https://doi.org/10.1007/s11538-024-01332-x), Theorem 7.2 and inverse attribution.
5. *Fast-nnt: fast, reproducible, and scalable neighbour network analysis in R, Python, and CLI* (2026),
   [doi:10.1093/bioinformatics/btag577](https://doi.org/10.1093/bioinformatics/btag577), primary indexed article record.
   It reports implementation improvements, which are credited; no benchmark is reproduced here.

Searches included NeighborNet/neighbor-net with “condition number”, “singular values”, “conditioning”,
“exterior power”, “spectrum”, “split weights”, and circular split matrices. Both search engines were
used, with primary-paper follow-up. No matching later closed formula was found. A negative search
is not a proof of priority, and specialist review remains pending.

## Novelty boundary

Proposed contribution: the exact compound identification, complete unitary diagonalization and
all-order even/odd conditioning formulas, plus their concrete certified weighting application.
Classical inverse formulas, prefix-sum/product ideas, Cauchy–Binet, finite Fourier orthogonality,
generic NNLS duality and generic safe-screening reasoning are background, not new claims.
