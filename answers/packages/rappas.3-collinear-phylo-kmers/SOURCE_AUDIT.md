# Source and novelty audit

Audit date: November 29, 2026 (America/Chicago).
Continuation: November 30, 2026 UTC (November 29 in America/Chicago).

## Repository exclusion

Base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
The root audit fetched 311 remote heads and searched all-history filenames and
commit subjects, main content, and all-state PRs for the RAPPAS/EPIK family.
No earlier attempt on `rappas.3` was found. The worker's independent content search
found no RAPPAS or phylo-k-mer result files outside `questions.tsv` in the initial
checkout. Absence in a bounded search is not a guarantee of novelty.

The continuation refreshed this search to 440 remote heads and 13,060 distinct
historical text blobs, together with all-state PR searches. It found the three
packages created in the first pass and the previously recorded App-SpaM
background citations; no additional earlier attempt on the selected targets
was found. The machine-readable refreshed record is
`checks/repository_audit.json`.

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
   positions/ghosts. The initial obstruction concerns one profile. The
   continuation separately derives two candidates' midpoint and pendant-ghost
   profiles on one finite tree and proves equality after the complete source
   maximum over both ghosts and all positions.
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
9. **Chernoff (1952).**
   [A measure of asymptotic efficiency for tests of a hypothesis based on the sum of observations](https://doi.org/10.1214/aoms/1177729330),
   [original journal record](https://www.jstor.org/stable/2236576).
   Likelihood-ratio decisions and multiplicative error estimates are classical.
   The continuation gives its finite minimum-risk and rational-envelope proofs
   directly; it does not claim Bayes optimality or the affinity argument as new.
10. **Fan, Legried and Roch (2022).**
    [An impossibility result for phylogeny reconstruction from k-mer counts](https://doi.org/10.1214/22-AAP1805),
    [primary journal issue](https://www.imstat.org/publications/aap/aap_32_6/aap_32_6.pdf), pp. 4893–4913.
    This establishes inconsistency for fixed-k count-based phylogeny reconstruction
    under a two-state substitution model. The general fixed-k obstruction is
    already known; it must not be presented as a discovery of this package.
    Our additional claim concerns a different supplied-reference statistic:
    RAPPAS's four-state maximum-over-position-and-ghost database for placement.

## Continuation: finite-tree and accuracy audit

The continuation re-read RAPPAS's long-read discussion and EPIK Section 2.1,
including midpoint placement, the prescribed pendant length, both ghost states,
and the maximum over positions/ghosts. The literal construction uses three
reference tips with equal centre-to-tip lengths `2t`, JC correlation `1/2` over
length `t`, and midpoint-to-ghost length `t`. Thus both candidate branches and
both ghost types are realized simultaneously under the source construction.

Additional searches included `RAPPAS EPIK phylogenetic placement positional
kmer Bayes consistency long reads` and `RAPPAS EPIK position consistency long
reads`, using both search engines and primary publication records. No earlier
source-specific finite-tree example or theorem resolving this positional-accuracy
direction was located. This bounded negative finding does not prove novelty.
The root refreshed the repository-wide history/PR audit for this continuation;
it is recorded separately from the original audit.

The new mathematical result is an explicit source-specific separation: identical
complete two-ghost databases coexist with a full-profile conditional Bayes error
of `1401/3872` for one marker pair and at most `(1024/1089)^m/2` for `m` pairs.
The chance comparison is for a fixed or read-independent randomized tie rule.
That conditional equality alone is not an impossibility claim for every classifier
given the common scalar score or the raw read. The later unconditional symmetry
argument supplies a separate information bound. The square-root affinity method and its product
factorization are standard; the rational envelope is an exact convenient
certificate, not a new general bound technique.

## Unconditional saturation continuation

Dedicated searches included `RAPPAS phylo kmer database saturation maximum
reference length fixed k consistency`, `"phylo-k-mers" "saturation"`, and
`"fixed k" "no statistically consistent" "k-mer" Roch`, using both search
engines. The original RAPPAS discussion already warns that small k and long
references can produce repeated phylo-k-mers and harm accuracy. Fan–Legried–Roch
provides a rigorous broader fixed-k count-based impossibility result. We found
no prior theorem giving the particular two-ghost saturation calculation below.
The novelty claim is bounded and source-specific, not a claim of a new generic
coupon-collection or statistical-consistency principle.

The supplied symmetric JC tree has posterior cap `85/106`, attained for a
matching unanimous reference column. Each such column has probability `53/2048`.
Every length-k word therefore attains the same branch score once its unanimous
reference block occurs. An explicit finite iid event/union-bound proof gives
failure probability at most `4^k(1-(53/2048)^k)^N` for N blocks, while an
independent exact joint reference/query envelope gives positional Bayes error at
most `(1023/1024)^(Nk)/2`. The reference law is the same under both candidate
origins, which is essential for the unconditional risk comparison.

This continuation fixes k and the true supplied tree parameters, uses full-length
known-coordinate ungapped iid reads, and analyzes the source database exactly.
It does not analyze parameter re-estimation, and its finite coupon bound can be
loose or vacuous at practical lengths. The positional predictor is the joint
Bayes rule; no corresponding accuracy theorem for the anchor optimizer is implied.

The final finite strengthening swaps the first two reference tips while preserving
the raw query. This exchanges the two joint candidate laws and preserves the
saturation event and both saturated database inputs. It proves the same finite
risk lower bound for **every deterministic classifier of the two complete
candidate databases and raw query**, including query-dependent tie decisions.
Raw reference alignment/profile inputs are excluded. The generic finite symmetry
argument is elementary; the source-specific realization and interfaces are the
claim.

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
not marked solved. The continuation closes simultaneous finite-tree realization
for a concrete family and proves strict conditional full-profile accuracy gains.
The subsequent unconditional result removes the rare-conditioning limitation
for this supplied-parameter iid tree model. Unknown offsets, indels, estimated
parameters, broader tree/profile classes, and the anchor optimizer's empirical
and statistical accuracy remain open.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
