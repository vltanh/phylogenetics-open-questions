# Sources and priority

## The question and the model

Rachel A. Parsons, Yunzhuo Liu, Parth Dua, Alexey Markin and Erin K. Molloy, [version 2 of April 12, 2026](https://www.biorxiv.org/content/10.64898/2026.01.20.700722v2), pp. 5–6, give the DLCoal convention. One locus starts at the root. Birth and loss rates are constant. Population sizes may depend on the branch. Definition 1 on p. 9 makes a single paralog pair in different child subtrees sufficient for a duplication tag. Conjecture 1 on pp. 9–10 concerns the optimal unrooted topology with correct roots and tags. The distinction between exclusion and agglomeration appears on p. 7, lines 139–157. The paper treats both counting rules. The [bioRxiv record](https://api.biorxiv.org/details/biorxiv/10.64898/2026.01.20.700722) gives the versions.

Zhang, Scornavacca, Molloy and Mirarab, [ASTRAL-Pro](https://doi.org/10.1093/molbev/msaa139), p. 3300, ask the broader consistency question. Definitions 2–6, Figure 7 and Proposition 1 on p. 3301 specify the equivalence classes by family, species set and anchor LCA. Lemma 2 on p. 3302 gives the eligible outside species. The [corrigendum](https://doi.org/10.1093/molbev/msab232) concerns the disjointness required at speciation nodes. Correct tags satisfy disjointness because distinct copies within a species are paralogs. Theorem 2 of the original article concerns duplication and loss without incomplete lineage sorting.

[Rasmussen and Kellis](https://doi.org/10.1101/gr.123901.111), Methods, p. 763, give the decomposition into coalescent subproblems. The daughter population is conditioned on completion. Its internal mergers can matter even in a short tree. [Hill, Legried and Roch](https://doi.org/10.1214/22-AAP1799), pp. 4683 and 4701, describe the model and the conditioning. Their sample complexity results and [Markin and Eulenstein](https://doi.org/10.1093/bioinformatics/btab414) concern unfiltered copies. Removing a copy from the family before assigning tags can change the accepted quartet set.

## Related results

[The per-locus example](https://github.com/vltanh/phylogenetics-open-questions/tree/41e8f66dc796b843fa19809e597c5b7e7bcee701/answers/packages/parsons2026.1-full-astral-inconsistency), [exclusion alone](https://github.com/vltanh/phylogenetics-open-questions/tree/8d129009a897f7f9452cb8444660d33aa10a55cf/answers/packages/parsons2026.2-exclusion-inconsistency) and [the agglomeration threshold](https://github.com/vltanh/phylogenetics-open-questions/tree/328ef9ce6be75367b2108d6acb018e3adb460726/answers/packages/parsons2026.4-agglomeration-threshold) use unequal branch widths. The calculation for distinct births with no unchosen sisters is due to that work. [Small-duplication consistency](https://github.com/vltanh/phylogenetics-open-questions/tree/7c84ba560418e56112b74f25b3d663e80aed37a6/answers/packages/astral-pro.6-small-duplication) and [parsimony roots and tags](https://github.com/vltanh/phylogenetics-open-questions/tree/30201efca8acb9d46d9ab19613e49cc0a5035dac/answers/packages/disco.1-small-duplication) concern other parameter regimes or other procedures.

The present construction uses the interaction of two unchosen sisters at common population size. Its rates stay fixed while the tree shrinks. The general recovery criterion concerns variation in edge lengths, and the exact transition compares the rules on the same tree. The existence of a counterexample allowing unequal widths is prior work.

## Search record, December 30, 2026

Queries combined the preprint title, DOI, authors and variants of “ASTRAL-Pro”, “A-pro”, “DLCoal”, “correct tagging”, “statistical consistency”, “inconsistency”, “quartet agglomeration” and “speciation quartets”. Searches covered arXiv, bioRxiv, Crossref, Europe PMC, OpenAlex, Hexagon Math, GitHub, Zenodo and DataCite, the Palomar registry and MathOverflow. The citation search followed the ASTRAL-Pro and DLCoal papers, the quartet consistency literature and forward links to the preprint through OpenAlex and [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.64898/2026.01.20.700722). The [citing preprint](https://doi.org/10.64898/2026.02.20.707019) and its [conference version](https://doi.org/10.1007/978-3-032-26891-4_9) concern gene tree parsimony. No independent treatment of this common-size counterexample or these recovery and crossing results was located. Database coverage, indexing delays and terminology limit that conclusion.

## Native score comparison

[ASTER at 6f987990e](https://github.com/chaoszhang/ASTER/tree/6f987990e276c059598ee5ad037dda577bcef02c/src) supplies `multitree.hpp` and `threadpool.hpp`. The harness in `checks/native_score.cpp` takes oracle-rooted genealogies, uses mother and daughter membership to tag the forks and follows the small-child-first traversal of `buildTree` in `astral-pro.cpp`. Only the focal species receive colors. Both the tripartition score and the four-color local support calculation are checked on the expanded copy trees. This checks the scoring routines in isolation. It makes no claim about the optimizer returned by a program using its own rooting, tagging or candidate search.

From a copy of the package, set `ASTER_SRC` to the pinned checkout’s `src` directory and run

```sh
mkdir -p "$HOME/.local/state/agent-scratch"
work=$(mktemp -d -p "$HOME/.local/state/agent-scratch" astral-score.XXXXXXXX)
c++ -std=c++17 -O2 -pthread -I"$ASTER_SRC" checks/native_score.cpp -o "$work/score"
python3 -B checks/verify.py --native "$work/score"
```

The Python enumeration uses exact rational arithmetic. It compares explicit triple ancestors and anchor sets with a traversal of eligible cells. For each row it accounts for all rankings by the number of interleavings. The mixed differences are $31/132300$ per locus and $1/1764$ for exclusion alone. The common-daughter checks include expanded daughter trees and choices with three or four affected marks.
