# Repository and literature audit

Audit date: **29 November 2026, America/Chicago** (30 November UTC). Question: `svdquintets.4`, Direct sequence-based inference, theoretical further work, Richards (2022), Section 6, p. 17. The catalog asks for methods assembling larger trees from quintet inputs, analogous to quartet assembly.

## Repository exclusion check

The baseline was main commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The initial audit covered all 286 pull requests then present, including closed work, and 307 branch heads. A continuation fetched 406 remote refs and reviewed the latest 100 all-state pull requests, numbers 275–374; this overlaps the original audit and covers the intervening PRs. Searches included IDs, titles, bodies and local source content, rather than only merged directories.

Exact question-ID scans over `.md`, `.tex`, `.lean` and `.py` content in all 406 fetched refs found no `svdquintets.4` approach. Additional all-state GitHub PR searches for `"svdquintets.4"` and `"quintet" "amalgamation"` returned no prior PR. Main-tree and branch searches also used `SVDquintets`, `quintet`, `quintet assembly`, `quintet amalgamation`, `tripartition`, and the Richards source. Catalog entries and background mentions were distinguished from attempts to solve this question.

The initial audit excluded 17 questions with prior repository approaches, including other direct-sequence and PoMo/summary-method work. This package was selected only after that exclusion. The four other question directories prepared in this research batch are separate PRs; none addresses intact weighted quintet assembly.

### Final publication refresh

A further overlapping all-state sweep covered PRs 357–456, completing coverage through all 455 PRs preceding this package's PR #456. Only adjacent [PR #450](https://github.com/vltanh/phylogenetics-open-questions/pull/450) matched the added quintet/Richards title-and-body search. Its body, README, paper, research/review records, definition/codec modules and computational checks were inspected at commit `74effb76012ab8514e46885583945dd1639aa1a7`. That package targets `allman2011.1`: physical MSC probability-model images and boundary fibres for fixed rooted quintet shapes. Its four/five-coordinate encoders and decoders are distinct from the arbitrary-score quartet-incidence image here. No intact-quintet assembly objective, tripartition optimizer, rank-11 quartet-score criterion or zero-agreement expansion theorem was found in that work.

The remote refresh contained **488 branch heads**. Excluding this package's own branch, all **487 other heads** were scanned across Markdown, TeX, Lean, Python and YAML for `svdquintets[.-]4`, `quintet.amalgamation` and `intact.quintet`; there were **zero matching lines**. The pre-publication exact-ID PR search was also empty. The final check found no previous repository approach to the chosen question.

These statements describe a dated public snapshot. They do not rule out later pushes, unpublished work or source phrased differently from the searches.

## Search strategy

Both available search engines were used, with primary sources preferred. Representative exact queries:

```text
"SVDquintets"
"quintet" "dynamic programming"
"quintet" "weighted" "dynamic programming" phylogenetic
"quintet" "quartet weights" linear
"quintet" "central taxon" quartet sum
"quintet" "quartet" "rank" "11"
"quintet" "dynamic programming" species tree Vachaspati Davidson
Allman Degnan Rhodes 2011 quintet quartet marginalization linear relations distribution
phylogenetic quartet marginalization 15 11 quintets rank
```

The review asked separately whether assembly already exists, whether the generic constrained recurrence is known, whether an intact-quintet tripartition objective was explicit, and whether the exact image criterion or zero-agreement failure was established. Existing marginalization of quintet distributions was not treated as a new contribution.

## Primary sources and what was inspected

### 1. Original question: Richards (2022)

A. Richards, *SVDquintets: a new tool for species tree inference*, [doi:10.1101/2022.06.01.494348](https://doi.org/10.1101/2022.06.01.494348).

The original audit used the [bioRxiv metadata API](https://api.biorxiv.org/details/biorxiv/10.1101/2022.06.01.494348) and Crossref metadata. The November 30 integration review inspected the full June 2, 2022 preprint preserved in the local paper library. In Section 6, p. 17, Richards asks for ways to infer larger trees from quintet inputs analogous to quartet assembly. The same section separately discusses sample sparsity and rank-based inference on larger taxon sets. The assembly request leaves choice of objective and search space open.

### 2. Compatible quintet systems: Calamai–Rubei (2016)

S. Calamai and E. Rubei, *Treelike quintet systems*, Séminaire Lotharingien de Combinatoire 76, B76a. [Primary PDF](https://www.mat.univie.ac.at/~slc/wpapers/s76calarube.pdf).

The full 14-page PDF text was accessible. The definitions, correspondence with quartet systems, and Theorem 21 were inspected. This establishes a treelike-system characterization through thinness, transitivity and saturation. It is prior compatibility theory, not an exact optimizer for arbitrary sparse, conflicting weighted intact quintets. We claim no new characterization of compatible complete quintet systems.

### 3. Generic dynamic programming and a quintet project: Vachaspati (2016)

P. Vachaspati, *Dynamic Programming for Phylogenetic Estimation*, CS598AGB, University of Illinois. [Primary slides](https://tandy.cs.illinois.edu/pranjal-598-march8.pdf).

The full PDF and extracted text were retrieved and searched. Slides 11–15 explain constrained optimization for arbitrary sums of tripartition scores; slide 45 mentions quintet-based inference with Ruth Davidson. PDF creation/modification metadata dates the lecture **8 March 2016**; an earlier working note's “2017” date was corrected. The inspected slides did not give the explicit intact-quintet local score proved here. The generic dynamic-programming framework is nevertheless prior work and is not claimed as new.

### 4. An existing assembly implementation: Yakici (2023)

B. A. Yakici, *Towards Accurate and Scalable Phylogenetic Inference Under Complex Evolutionary Models Using Neural Networks*, MSc thesis, Rice University. [Primary thesis](https://repository.rice.edu/server/api/core/bitstreams/c3b88366-0c39-43ae-9171-449df413ab4a/content).

The full thesis was downloaded and text-extracted. The MRP methodology, quintet-assembly procedure and relevant simulation/avian applications were inspected, including the assembly of 2,640 quintets on 33 taxa. It uses matrix representation with parsimony. **Thus the broad request for a method assembling larger trees from quintets has already been addressed in literature.** This fact is stated in the manuscript, README and PR. An exact intact-agreement optimizer is a different objective, not a rebranding of that parsimony implementation.

### 5. Established exact constrained optimization

D. Bryant and M. Steel (2001), *Constructing optimal trees from quartets*, Journal of Algorithms 38, 237–259. [doi:10.1006/jagm.2000.1133](https://doi.org/10.1006/jagm.2000.1133).

Publisher metadata and abstract were accessible. The attempted [author PDF](https://www.maths.otago.ac.nz/~dbryant/Papers/01jalg.pdf) and CiteSeer full text returned HTTP 403. The generic constrained recurrence was additionally verified directly in the primary Vachaspati lecture slides. The exact tree-DP framework is credited to prior work.

P. Vachaspati and T. Warnow (2018), *SVDquest: Improving SVDquartets species tree estimation using exact optimization within a constrained search space*, Molecular Phylogenetics and Evolution 124, 122–136. [doi:10.1016/j.ympev.2018.03.006](https://doi.org/10.1016/j.ympev.2018.03.006). This is the quartet-optimization precedent already reviewed in the separate `svdquest.4` investigation. Its objective and constrained-search direction are cited, not presented as new here.

### 6. Quintet-to-quartet marginalization: Allman–Degnan–Rhodes (2011)

E. S. Allman, J. H. Degnan and J. A. Rhodes, *Identifying the rooted species tree from the distribution of unrooted gene trees under the coalescent*. [Primary author PDF](https://jarhodesuaf.github.io/papers/STfromUnrootedGTs.pdf).

The full 30-page PDF/text was retrieved and searched. Section 4.3, Lemma 5 on restriction/marginalization, Proposition 7 and the discussion were inspected. This provides established distributional marginalization and identifiability context. No claim to invent that map is made. The inspected material did not provide the present necessary-and-sufficient image characterization for an arbitrary quintet **score table**, or the specified expansion approximation failure.

### 7. Recent quintet concordance factors: Cummings et al. (2026)

*Identifiability of phylogenetic networks and quintet concordance factors*, [arXiv:2608.03544](https://arxiv.org/abs/2608.03544), [primary PDF](https://arxiv.org/pdf/2608.03544).

Direct download of the full 31-page primary PDF succeeded despite a web-tool access failure. Sections 2.3–2.4 and Example 2.1 were inspected, and the full text was searched for rank, marginalization and quartet statements. It concerns network concordance-factor identifiability and existing marginalization operations. No arbitrary-score representability characterization or intact-agreement approximation guarantee was found in the inspected material.

“Full text retrieved” means the text was available and searched, with relevant sections read. It does not mean every page of a long thesis or article was reviewed line by line.

## Bounded novelty conclusion

The literature already supplies quintet assembly methods and a general framework for optimizing additive tripartition scores. The present package makes the intact-quintet objective explicit and proves its actual-tree locality, then provides a concrete exact rational implementation with infeasibility handling and constrained/unrestricted modes. Its stronger structural contributions are the complete fixed-five-taxon quartet-score image criterion, constructive rank-11 description, and a unique zero-agreement winner under naive expansion.

No earlier repository attempt at this question was found. No inspected source states the full result package above. This is a bounded search conclusion, not proof of historical priority. Statistical input inference, adequacy of guide families and global interactions across many five-taxon score tables remain outside the claim. The **Claimed** label applies to the stated deterministic results; it does not assert that every statistical extension of SVDquintets is settled.
