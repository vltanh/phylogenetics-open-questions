# Source and novelty audit

Audit date: November 29, 2026 (America/Chicago).

## Repository exclusion

Base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
The root audit fetched 311 remote heads and searched all-history filenames and
commit subjects, main content, and all-state PRs for the RAPPAS/EPIK family.
No earlier attempt on `rappas.3` was found. The worker's independent content search
found no RAPPAS or phylo-k-mer result files outside `questions.tsv` in the initial
checkout. Absence in a bounded search is not a guarantee of novelty.

## Selection among the oldest questions

| Question | Finding | Decision |
|---|---|---|
| `rappas.1` (2019), parallelization | EPIK is a published parallel successor; its Section 3.2 describes shared-memory parallel placement. This does not assert that every original RAPPAS preprocessing stage was parallelized. | Credit the published answer to the placement part; do not claim it as new. |
| `rappas.2` (2019), approximate matching for gappy alignments | The source already implements skipping certain reference-gap intervals; weighted approximate matching and probabilistic alignment have broad prior literature. No source-specific new result was established in this audit. | Defer. |
| `rappas.3` (2019), reference-position consistency | The source explicitly requests it. EPIK's query score still aggregates max-over-position scores. No positional RAPPAS/IPK implementation or theorem resolving the long-read accuracy request was located. | Selected: exact scoped objective, implementation, and summary obstruction; **Partial**. |
| `rappas.5` (2019), indexing and discriminant k-mers | IPK/EPIK implements information-based filtering, efficient lookup and an on-disk construction mode. | Published practical resolution of the requested direction; no novelty claim. |

## Primary sources inspected

1. **Linard, Swenson and Pardi (2019).**
   [Rapid alignment-free phylogenetic identification of metagenomic sequences](https://doi.org/10.1093/bioinformatics/btz068).
   Section 4.2 requests reference-coordinate consistency. The core source model
   multiplies independent-column probabilities and retains a maximum over
   positions/ghosts. The new obstruction uses one profile, so it already applies
   before loss from ghost aggregation.
2. **Romashchenko et al. (2023), EPIK.**
   [Primary article](https://doi.org/10.1093/bioinformatics/btad692),
   [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC10701097/).
   Equations (1) and (3), Sections 2.3 and 3.2 establish the unchanged positional
   summary and the existing parallel/filtering improvements. It is essential
   prior work, not a result introduced here.
3. **SHERPAS (2021).**
   [Rapid screening and detection of inter-type viral recombinants using phylo-k-mers](https://doi.org/10.1093/bioinformatics/btaa1020).
   [Full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC8016494/), Section 2.2.
   Its query-window analysis for recombination still uses a database that takes
   maxima over reference positions. Query-window localization alone does not
   recover the missing reference order.
4. **Eppstein, Galil, Giancarlo and Italiano (1992).**
   [Sparse dynamic programming I](https://doi.org/10.1145/146637.146650).
   [Author description](https://ics.uci.edu/~eppstein/pubs/p-sparsedp.html).
   Sparse fragment dynamic programming and geometric acceleration are classical.
5. **Abouelhoda and Ohlebusch (2005).**
   [Chaining algorithms for multiple genome comparison](https://doi.org/10.1016/j.jda.2004.08.011).
   [Author manuscript](https://www.uni-ulm.de/fileadmin/website_uni_ulm/iui.inst.190/Mitarbeiter/ohlebusch/PAPERS/JDA05.pdf).
   Further general chaining background.
6. **Mäkinen and Sahlin (2020).**
   [Chaining with overlaps revisited](https://doi.org/10.4230/LIPIcs.CPM.2020.25).
   The published abstract expressly gives `O(H log H)` for uniform-length
   overlapping anchors. This rules out claiming our running-time order or the
   idea of overlap-aware chaining as new.
7. **Jain, Gibney and Thankachan (2022).**
   [Algorithms for colinear chaining with overlaps and gap costs](https://doi.org/10.1089/cmb.2022.0266).
   Treats broader overlap/gap objectives and relates anchored edit distance to
   chaining. Our zero-gap-cost, same-diagonal overlap objective is narrower.
8. **Rizzo and Groot Koerkamp (2026).**
   [Revisiting O(n log log n) chaining for anchored edit distance](https://doi.org/10.4230/LIPIcs.WABI.2026.13).
   Further improved chaining algorithms; inspected to avoid presenting a
   longstanding sparse-DP technique as a new general result.

## Search record and novelty boundary

Searches included `RAPPAS approximate matching`, `RAPPAS positions longer`,
`phylo-k-mers collinear`, `phylo-k-mers chaining`, `RAPPAS inexact gaps`,
`EPIK parallel k-mers`, and general overlapping-chaining literature. Both search
engines and primary papers/official publication pages were used. SHERPAS and
the 2025 k-mer-frequency embedding work were screened as descendants/neighbours.

Nonuniqueness of a sequence from its k-window spectrum is classical. The note
does not claim a new generic reconstruction impossibility. Its specific
contribution is a positive normalized probability-matrix family preserving
every max-over-position score, coupled to the RAPPAS positional request.
Similarly the exact chaining objective is an application and formalization of
standard dynamic-programming ideas, with a concrete overlap accounting proof.

No empirical long-read accuracy result is asserted. The original request is
not marked solved. The proof targets concern independent-column profile inputs,
not their simultaneous realization on an evolutionary tree. Stronger placement
guarantees remain open.
