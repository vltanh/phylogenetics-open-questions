# Source audit for parsons2026.1

- Parsons, Liu, Dua, Markin and Molloy state Conjecture 1 on pp. 9–10 of the April 2026 version. It concerns the optimum of the full ASTRAL-Pro objective under DLCoal, assuming correct rooting and tagging. Definition 1 says that a pair of paralogs across the two children suffices to tag a duplication. Section “DLCoal Model,” pp. 5–6, has branch-specific widths, constant birth and death rates, and one initial root locus. The April preprint separates the agglomerating objective from the exclusion-only simplification. [Version 2](https://www.biorxiv.org/content/10.64898/2026.01.20.700722v2), [official version record](https://api.biorxiv.org/details/biorxiv/10.64898/2026.01.20.700722).
- Zhang, Scornavacca, Molloy and Mirarab, *ASTRAL-Pro: Quartet-Based Species-Tree Inference despite Paralogy*, Definitions 2–6 and Proposition 1, p. 3301, count equivalence classes by species and anchor LCA. Their Fig. 7 and Definitions 2–3 locate the anchor LCA at the quartet root for a balanced restriction and at the ingroup triple root for a pectinate restriction. Lemma 2, p. 3302, gives a second count through descendant and eligible outside species sets. The executable has independent counters for the two descriptions. Rasmussen and Kellis allow branch-specific population sizes and use bounded daughter coalescence. The single-terminal-birth daughter edge contains one sampled lineage. [PL objective](https://doi.org/10.1093/molbev/msaa139), [DLCoal model](https://doi.org/10.1101/gr.123901.111).
- The exact native check uses `src/multitree.hpp` at ASTER revision `6f987990e276c059598ee5ad037dda577bcef02c`. It feeds the true rooted tree with terminal-only tags to the same scorer representation constructed by `buildTree` in `src/astral-pro.cpp`. The harness sums both species-tree tripartition weights and checks the four-color local support counts for a single four-species set. The harness takes oracle roots. [Pinned source](https://github.com/chaoszhang/ASTER/tree/6f987990e276c059598ee5ad037dda577bcef02c).
- Bounding the number of marked quartet choices also bounds the anchor-class score. The exclusion count and the unfiltered quartet method use distinct objective functions. [Exclusion-only score](https://github.com/vltanh/phylogenetics-open-questions/pull/1903), [unfiltered quartet method](https://doi.org/10.1093/bioinformatics/btab414).

Compile the optional harness from the package directory using the pinned ASTER checkout and an output path in persistent scratch.

```sh
c++ -std=c++17 -O2 -pthread -I/path/to/pinned/ASTER/src checks/native_score.cpp \
  -o ~/.local/state/agent-scratch/native-score-aster
python3 checks/verify.py --native ~/.local/state/agent-scratch/native-score-aster
```

Marked-choice and eligible-species-set enumeration agree with both native scoring routines on the rooted fixtures. The two-double-lineage pattern has exact totals of 452, 420 and 420 over 2,700 equally likely histories.
