# Scalable-alignment selection and previous-work audit

Audit date: 2026-11-29 (America/Chicago). Catalogue and base commit:
`0960bcc7ac47dc7e28b8be676aaefecac5665507` in
[`vltanh/phylogenetics-open-questions`](https://github.com/vltanh/phylogenetics-open-questions).

The exact family `Scalable alignment` contains 170 questions, of which 67 are
classified as theoretical: 60 open, three partial, and four solved at this
revision. A catalogue `open` marker was not treated as evidence of an unresolved
research problem.

## Repository screen

The coordinating agent fetched all origin branches, inspected the root trees
of all 309 remote references (including the symbolic origin/HEAD reference),
searched all-reference commit messages for the theoretical question identifiers,
and retrieved all 286 pull requests returned by the all-state collection on three
pages. Their full titles and bodies were searched, and the selection records of the
earlier scalable-alignment packages were read. This screen found the following
previous attempts, which were excluded:

| Question | Previous repository work |
| --- | --- |
| `paralign.4` | [PR #117](https://github.com/vltanh/phylogenetics-open-questions/pull/117), sharp best-band score loss |
| `grasso2004.2` | [PR #136](https://github.com/vltanh/phylogenetics-open-questions/pull/136), faithful branch profiles |
| `papara.3` | [PR #115](https://github.com/vltanh/phylogenetics-open-questions/pull/115), likelihood-driven mismatch erasure |
| `sate-ii.1` | [PR #17](https://github.com/vltanh/phylogenetics-open-questions/pull/17), GTR alignment degeneracy |

The screen found no earlier question directory, targeted commit, or PR for
`dialign-p.1`, `witch-ng.1`, or `witch-ng.2`. Nearby alignment research on greedy
trace obstructions, alignment masks, gap scoring, and other catalogue families
was also excluded from the new work. These are dated repository-search findings,
not a guarantee against unpublished work or later concurrent contributions.

A final pre-push refresh inspected all 352 remote-reference root trees and
all remote commit subjects, then retrieved and searched all 319 all-state PR
titles and bodies. It again found no earlier attempt for these three exact
question identifiers. Separate GitHub exact-ID PR searches also returned no
results. The refresh preceded creation of this batch's branches and PRs on
GitHub; the local research branches are not counted as prior work.

## Literature findings that changed the choice

| Candidate | What was already established | Selection consequence |
| --- | --- | --- |
| `lagan.3` (2003) | [Shuffle-LAGAN](https://doi.org/10.1093/bioinformatics/btg1005) directly introduces rearrangement-aware glocal alignment using LAGAN. | The original broad algorithmic extension has a published answer. |
| `paralign.3`, `paralign.5` (2001) | [DIAMOND (2021)](https://doi.org/10.1038/s41592-021-01101-x) supplies SIMD protein search and translated frameshift alignment. | The broad capability is established; this does not demonstrate a ParAlign-specific code extension or a universal sensitivity theorem. |
| `grasso2004.3` (2004) | Profile fusion overlaps the representation and scoring issues already approached in PR #136; fast guide-tree methods are established elsewhere. | Avoid a closely overlapping repackage. |
| `papara.4` (2011) | [PaPaRa 2.0, Section 2.1](https://cme.h-its.org/exelixis/pubs/Exelixis-RRDR-2012-5.pdf) uses a binary continuous-time gap model and Felsenstein pruning. | The proposed binary-likelihood gap propagation is already addressed. |
| `papara.2` (2011) | [Wegmann's 2019 thesis](https://cme.h-its.org/exelixis/pubs/masterJohanna.pdf) studies k-mer screening to reduce ancestral-profile comparisons, with empirical misses. | Partial literature progress; a generic branch-and-bound lemma alone would be insufficient new progress. |
| `papara.5` (2011) | PaPaRa 2.0 retains parsimony residue vectors; [PAGAN (2012)](https://doi.org/10.1093/bioinformatics/bts198) provides related probabilistic phylogeny-aware graph extension. | The precise residue-vector question is not declared solved, but broad novelty is weak. |
| `blackshields2010.1` (2010) | [Oliynyk and Ponomarchuk (2020)](https://serdica.math.bas.bg/index.php/serdica/article/view/197) completely characterize metric dimension of finite ultrametric spaces. | Do not present a resolving-landmark characterization as a new solution to mBed seed selection. |
| `katoh2012.1` (2012) | [EMMA (2023)](https://doi.org/10.1186/s13015-023-00247-x) supplies scalable constrained alignment addition and documents the remaining quadratic MAFFT bottleneck. | Broad scalable addition already has a substantial answer; MAFFT-specific limitations are not claimed closed. |
| `witch.4` (2022) | [WITCH-NG (2023)](https://doi.org/10.1093/bioadv/vbad024) replaces weighted GCM with exact dynamic programming. | Work on the separate remaining speed questions, not the already-published replacement. |
| `witch-ng.2` (2023) | [UPP2 (2023)](https://doi.org/10.1093/bioinformatics/btad007) uses hierarchical HMM search; [BanditUPP (2024)](https://doi.org/10.1093/bioinformatics/btae225) estimates a k-mer proxy score. | Credit these methods; distinguish exact selection certificates from heuristic or proxy-score selection. |

## Priority and scope of this batch

1. **`dialign-p.1` (2004).** Oldest selected, sharply stated computational target:
   characterize the parallel complexity of exact priority-preserving greedy
   anchor acceptance. The original request for practical parallel speedups is
   broader, so this is a Partial result.
2. **`witch-ng.1` (2023).** A concrete implementation opportunity verified against
   pinned upstream code: replace its dense compressed consensus grid with sparse
   processing, including its existing traceback choices. Classical sparse-chain
   methods are credited; the application and exact tie handling are stated
   separately from that background.
3. **`witch-ng.2` (2023).** Establish a strict failure family for unboundedly bad
   hierarchical selection on nested, trained profiles, and a safe selection
   framework with explicit admissible bounds. Production HMMER score corrections
   and complete biological speed evaluation remain outside the proved scope.

Separate agents developed the three questions concurrently. Each question has
one new directory and one PR. Numbered mathematical statements are mapped to
Lean declarations; implementation checks, source review, complexity arguments,
and external literature dependencies are identified explicitly. Lean compilation
and external Palomar submission are not claimed.

## Additional exact-search precedent for `witch-ng.2`

The targeted HMM-search audit also found [SPIRAL (KDD 2008)](https://doi.org/10.1145/1401890.1401924)
and its [extended author paper](https://www.tkl.iis.u-tokyo.ac.jp/new/uploads/publication_file/file/342/Fujiwara_TKDD200909.pdf).
They already establish exact best-state-path HMM model search using optimistic
bounds and discuss top-k queries. This rules out presenting generic exact HMM
search or a top-k extension as new. The question package instead leads with
the concrete nested-training failure family and treats its Forward-sum
certificate as a sufficient-condition specialization. Final corrected HMMER
score bounds and production speed evaluation remain open.

The final question-specific publication check inspected 459 remote-reference
root trees and their commit subjects, finding no `witch-ng.2` attempt. GitHub
PR search returned the related `witch-ng.1` PR #385 from this same batch;
its title/body contains no literal `witch-ng.2` and it concerns a distinct
consensus-kernel problem. See `checks/prepush_question_check.json`.
