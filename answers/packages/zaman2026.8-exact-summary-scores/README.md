# Exact fixed-tree scores in released ASTRAL-X and STELAR-X

[Zaman, Jahin Ibn Momin and Bayzid (2026)](https://doi.org/10.1371/journal.pcbi.1014782), §5, p. 27, report overflow while scoring supplied species trees against gene trees with ASTRAL and STELAR, including their 500-taxon simulations. The question in [zaman2026.8](../../../questions/zaman2026.8.json) concerns that scoring step. Section 3.3, p. 8, defines the raw score as a count of shared induced topologies. It divides by the count of possible structures when reporting normalized results. Table 1 gives 1,000 gene trees for the 500-taxon setting.

## Matching the numerator and denominator

For arity $r$, let $T$ be the candidate species tree, $G_i$ gene tree $i$ and $X_i$ their common tip set. The raw numerator is the sum, over loci and $r$-subsets of $X_i$, of the indicator that the two induced subtrees are resolved and have equal topology. Quartets compare unrooted shapes. Triplets compare rooted shapes and use the supplied roots. Missing taxa contribute no tuples for that gene, and unresolved shapes receive zero credit. For the complete-data design with $k$ genes on $n$ taxa, use exactly the authors' denominator $k$ times $n$ choose $r$. Other normalization conventions can give different ratios on incomplete or unresolved input.

[Brodal et al. (2013)](https://doi.org/10.1137/1.9781611973105.130), the source's ref. 87, give efficient pair comparisons. For both arities, class A of [Sand et al. (2014), §2](https://doi.org/10.1093/bioinformatics/btu157) is exactly the per-locus summand above. The `-v` flags of the [tqDist binaries](https://www.birc.au.dk/~cstorm/software/tqdist/) expose that component. The total distance and the shared-unresolved count are different statistics.

The sequel implementations use compressed cluster intersections and score weights directly. STELAR-X sums triplets at the candidate's rooted subtree branching events. ASTRAL-X counts each matching quartet at the two branching vertices of the induced quartet and divides its raw weight sum by two. It scores the unrefined gene trees, so multifurcations change the count in the intended way. The count is output in decimal as `QUARTET_SCORE` or `TRIPLET_SCORE`. These are dedicated supplied-tree modes. They skip inference of a candidate.

## Pinned implementations

- **ASTRAL-X v1.1.0**, released October 12, 2026. Linux artifact source commit `8909e8be7f89fd5eb7467027628f21eccc4fd586`. The fixed scorer preserves unresolved candidate nodes and counts only resolved shared quartets. [Release](https://github.com/aaniksahaa/ASTRAL-X/releases/tag/v1.1.0), [fixed scorer](https://github.com/aaniksahaa/ASTRAL-X/blob/8909e8be7f89fd5eb7467027628f21eccc4fd586/src/astralx/dp/FixedTreeScorer.java), [methods preprint](https://doi.org/10.64898/2026.07.31.742122).

- **STELAR-X v2.0.0**, released September 18, 2026. Linux artifact source commit `d54bbeef6b8876c05e011e84029ac29636cd3d2b`. The fixed scorer uses original rooted gene partitions, or their tree-walk equivalent. The rooted inputs use an explicit top-level binary root in this release. [Release](https://github.com/aaniksahaa/STELAR-X/releases/tag/v2.0.0), [fixed-tree entry point](https://github.com/aaniksahaa/STELAR-X/blob/d54bbeef6b8876c05e011e84029ac29636cd3d2b/src/stelarx/Main.java#L1240), [published method](https://doi.org/10.1101/gr.282257.126).

Both packages accept one Newick gene tree per line and use `-c species.tre` to score a supplied tree. The candidate normally carries all taxa in the input gene-tree collection. Keep the default exact arithmetic or pass `--large-n-score-type int128`. Both tools use signed Java `long` on ordinary sizes, promoting weight and score sums to a two-word integer if the conservative taxon-by-gene estimate exceeds their long-safe threshold. This handles large supported inputs without the reported narrow-integer score problem. The bound is finite and parser, index and memory constraints still apply. The alternative `double` path is approximate. [ASTRAL-X accumulator selection](https://github.com/aaniksahaa/ASTRAL-X/blob/8909e8be7f89fd5eb7467027628f21eccc4fd586/src/astralx/weight/WeightTable.java#L90), [STELAR-X accumulator selection](https://github.com/aaniksahaa/STELAR-X/blob/d54bbeef6b8876c05e011e84029ac29636cd3d2b/src/stelarx/weight/WeightTable.java#L88).

## Reproduction and scope

The accompanying [check](check_releases.py) runs the original binary releases in CPU mode. Pass it paths to the two unpacked launchers and a scratch directory. It enumerates tuples independently on small inputs with missing taxa, within-gene multifurcations and an unresolved candidate. The matching rooted triplet and unrooted quartet counts are respectively 43 and 32 for the binary candidate, and 41 and 27 for the unresolved candidate. On 1,000 identical synthetic binary trees with 500 tips, their scores are 20,708,500,000 triplets and 2,573,031,125,000 quartets. The latter counts both exceed signed 32-bit range and match exactly in normal mode and when the test forces the wide integer branch. Both archive SHA-256 digests were checked against the published checksums.

This reproduces the count at the cited input dimensions with synthetic trees. The two large test counts fit signed 64-bit, so the check exercises the wider path by explicitly selecting it. The older failing run and its immediate cause were outside this comparison. The result applies to the supported rooted and unrooted scoring modes of the released successors.

| Linux x86-64 archive | SHA-256 |
|---|---|
| `astralx-1.1.0-linux-x86_64.tar.gz` | `0b42bd27ee37a183ac950e87dd21c43ba60d9b370d7f256e8bffa692c20e7169` |
| `stelarx-2.0.0-linux-x86_64.tar.gz` | `04c1149509e8448d7c1a189d9cfb6bcde913039d98f42cde0ceb558303fa0f7e` |

Anik Saha and Md Shamsuzzoha Bayzid developed the successor methods and software. The-Anh Vu-Le and OpenAI Codex curated the record. OpenAI Codex checked the versioned source and generated the synthetic reproductions.
