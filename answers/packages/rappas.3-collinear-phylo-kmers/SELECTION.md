# Selection and continuation audit

Audit date: November 29, 2026 (America/Chicago). Main/base commit:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The user requested further work toward closure, or a switch to other untouched
questions. Three agents pursued distinct tracks in parallel. The first pass's
three PRs are preserved; this pass strengthens the existing RAPPAS result and
opens separate packages for two new questions.

## Decisions

| Question | Decision |
| --- | --- |
| `rappas.3` (2019), PR #363 | Strengthen the existing Partial result: test the independent-profile obstruction inside a finite Jukes–Cantor tree using the source ghost construction, and quantify the benefit of positional evidence on arbitrarily long reads. Full-profile Bayes placement must be distinguished from the existing anchor optimizer; gapped-read and empirical performance remain separate. |
| `balaban2022.2` (2022) | Pursue rate variation in TK4. General known-rate-law spectral correction is established prior art, not a new contribution. The additional target is exact reconstruction from NSB population summaries and the distinction between unknown Gamma-shape identification at unequal composition with positive decays, and ambiguity at balanced composition or a reducible boundary. See the package paper for the proved scope. |
| `romashchenko2023.2` (2023) | Pursue an exact nearby-matrix update algorithm, retaining occurrence-level rejected-prefix information. Explicitly account for anchor-index construction, zero probabilities, repeated updates, and worst-case output changes. |
| `balaban2022.6`, PR #367 | Already completed in the first pass: exact streaming quotient statistics. No duplicate question package. |
| `romashchenko2023.1`, PR #369 | Already completed in the first pass: exact all-level chained windows. No duplicate question package. |
| `balaban2022.5` | Standard MinHash is prior art. Deferred in favor of the stronger rate-variation and identifiability question; no new sketch guarantee is claimed here. |
| `rachtman2022.1` | Deferred. A full convergence rate requires a specified joint regime for read count, genome size and sketch size, and control of Skmer's coverage estimator. A fixed sketch creates a noise floor; a generic delta-method observation would not close the original question. |
| `app-spam.1` | Blanke's dissertation, *Alignment-free Phylogenetic Placement and its Applications* (title page: 2022), explicitly discusses additional placement heuristics and uncertainty measures. This must be checked before claiming a new solution. The complete thesis was not retrieved in this pass, so no full literature-closure claim is made. |

The older literature outcomes from the first pass remain relevant:
`skmer.1` is answered by APPLES (2020); `rappas.1` and `rappas.5` are
substantially addressed by IPK/EPIK (2023). MISA partly addresses `skmer.5`,
and repository PR #165 already studies related mixture identifiability, so
that overlapping route was excluded. These are published or existing results,
not new claims of these packages.

## Repository search

The refreshed audit fetched **440 remote heads**, checked all-history filenames
and commit subjects, and scanned **13,060 distinct historical text blobs**
(`.md`, `.tex`, `.lean`, `.py`, `.yaml`, `.yml`). The exact search expressions,
scope and matching excerpts are recorded in `checks/repository_audit.json`.

The only family matches were the three first-pass packages and four older
App-SpaM background citations in `multi-spam.1-branch-lengths`. Exact all-state
PR searches for `app-spam.1`, `app-spam.2`, `romashchenko2023.2`,
`balaban2022.2`, `balaban2022.5` and `rachtman2022.1` returned no previous
attempts at the time of screening. This bounded audit does not certify universal
novelty. Each package separately credits the relevant prior algorithms and theory.

## Primary sources for screening

- APPLES: https://doi.org/10.1093/sysbio/syz063
- IPK/EPIK: https://doi.org/10.1093/bioinformatics/btad692
- MISA: https://doi.org/10.1093/bioinformatics/btaa489
- NSB: https://doi.org/10.1093/bioadv/vbac055
- Gu–Li (1996), general reversible rate-variation correction:
  https://doi.org/10.1073/pnas.93.10.4671
- Waddell–Steel (1997), general reversible rate-variation correction:
  https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/ws97.pdf
- Rachtman et al. (2022), subsampling:
  https://doi.org/10.1016/j.cels.2022.06.007
- Blanke dissertation:
  https://ediss.uni-goettingen.de/bitstream/11858/14554/1/PhDThesis_MBlanke.pdf
