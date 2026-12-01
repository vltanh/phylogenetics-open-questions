# Repository and literature audit

Audit date: **2026-11-29 (America/Chicago)**. Catalogue snapshot: main commit
`0960bcc7ac47dc7e28b8be676aaefecac5665507`. The exact row is copied in `source-question.tsv`.

## Repository exclusion search

The initial audit inspected the complete main-tree directory listing and `drafts.tsv`,
286 pull-request records (all states, including their descriptions), and 307 branch names.
Searches included the exact prefix `huber2018-hierarchies`, `closed sets`, `SN-sets`,
`SN-tree`, and `lowest stable`. Dedicated GitHub PR searches for the exact prefix also
returned no earlier result. A final 287-PR recheck found no match; the added PR was unrelated.
No earlier package or approach to question `.5` was found.

Older structural candidates `semple2015.1` and `semple2018.1` were initially inspected;
the concrete closure algorithm was selected because an exact reduction appeared to close the
whole question quickly. `docker2019.1` was excluded because PR 28 already approached it;
`lafond2024.1` already has a main-branch package. This package does not duplicate those tracks.

The audit is a documented search, not a guarantee about every unindexed text in every historic
commit or about priority in all unpublished work.

## Primary sources actually read

1. **Huber, Moulton and Wu (2019; online 2018).** *Hierarchies from Lowest Stable Ancestors in
   Nonbinary Phylogenetic Networks*, Journal of Classification 36, 200–231.
   [DOI](https://doi.org/10.1007/s00357-018-9279-5),
   [author-hosted published PDF](https://ueaeprints.uea.ac.uk/id/eprint/65193/4/JoC_Huber_etal.pdf).
   Section 5 defines the generalized SN-sets, allows multiple shapes per support and proves the
   dense hierarchy and pair-closure properties. Corollary 5.7 gives the network interpretation.
   Section 8, p. 230, explicitly asks for an improvement over `O(n^5)` on arbitrary dense triplet
   systems, referring to the faster binary algorithm below.
2. **Jansson, Nguyen and Sung (2006).** *Algorithms for Combining Rooted Triplets into a Galled
   Phylogenetic Network*, SIAM Journal on Computing 35, 1098–1121.
   [DOI](https://doi.org/10.1137/S0097539704446529),
   [author-hosted PDF](https://www.df.lth.se/~jj/Publications/triplets_to_gn7_SICOMP2006.pdf).
   Section 3.1, particularly Theorems 4–5 and Lemmas 8–13, already provides the pair-graph
   characterization and cubic SN-tree algorithm for dense binary triplets. Its density definition
   permits more than one binary shape on a support. The binary result is credited and used as an
   existing theorem, not claimed as new.
3. **Jansson and Sung (2006).** *Inferring a Level-1 Phylogenetic Network from a Dense Set of
   Rooted Triplets*, Theoretical Computer Science 363, 60–68.
   [DOI](https://doi.org/10.1016/j.tcs.2006.06.022),
   [author-hosted PDF](https://df.lth.se/~jj/Publications/ipnrt8_TCS2006.pdf).
   Figure 4 and Lemma 7 give the earlier cubic computation for one pair closure. This is distinct
   from the cubic computation of the entire SN-tree in the SIAM paper.
4. **Sharir (1981).** *A strong-connectivity algorithm and its applications in data flow analysis*,
   Computers & Mathematics with Applications 7, 67–72.
   [DOI](https://doi.org/10.1016/0898-1221(81)90008-0).
   This is credited for the standard two-pass SCC algorithm; its publication metadata was verified.

## Search coverage and conclusion

Both available web search engines were used. Searches included the exact Huber title, the title
with “algorithm” and recent years, `"nonbinary" "SN-sets" algorithm cubic`,
`"closed sets" "phylogenetic" algorithm`, `"nonbinary triplet" "SN"`, and
`Jansson Nguyen Sung 2006 "SN-tree"`. The targeted searches found the original question and the
published binary engine, but did not identify a later paper explicitly establishing this exact
nonbinary reduction or the crossing-mask query lower bound.

**Already answered in literature:** the entire binary cubic engine and its structural
characterization. **Claimed contribution here:** lossless extension to all dense possibly nonbinary
triplet systems, an implicit-neighbour quadratic-workspace implementation, and an exact
worst-case query lower bound. The reduction is short; no claim of a new binary algorithm or a
broad new network-reconstruction theory is made. Independent specialist priority review remains
appropriate before publication.
