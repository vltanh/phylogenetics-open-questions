# Source and verification audit

The original work describes the top-hit initializer in “Selecting the Best Join,” pp. 1644–1645. Its first (2m) candidates are ranked by the neighbor-joining criterion. It estimates a list only from a close enough neighbor and leaves the initialization bound open. The paper gives an empirical speed observation without quantifying over an input distribution. [Price, Dehal and Arkin, 2009](https://doi.org/10.1093/molbev/msp077)

The author's release source supplies the exact close-distance, coverage and seed-order tests that the paper summarizes. In both 1.0.0 and 1.0.5, `SetAllLeafTopHits` tests the gate with default multiplier 0.75. `CompareSeeds`, `SetBestHit`, `SortSaveBestHits`, `TransferBestHits`, `SetCriterion` and `SeqDist` specify the order and evaluations. `SetBestHit` includes the self entry in the full list, and `SortSaveBestHits` omits it from the saved list. In 1.0.0, the leaf-site loop is in `SeqDist`. Versions 1.1.0 and 2.0.0 use the logarithmic multiplier. [1.0.0](https://microbesonline.org/fasttree/FastTree-1.0.0.c) · [1.0.5](https://microbesonline.org/fasttree/FastTree-1.0.5.c) · [1.1.0](https://microbesonline.org/fasttree/FastTree-1.1.0.c) · [2.0.0](https://microbesonline.org/fasttree/FastTree-2.0.0.c)

The 2010 article's Discussion, p. 6, gives the guide-phase time for FastTree 2.0 and reports the 2.1 second-level scaling and simulations. FastTree 2.2.0 still uses the gate in its default mode. Its `-fastest` flag allows certain transfers despite a failed close test. The 2.2.0 code treats very small positive distances with equal coverage as identical. The full-scan witnesses have all distances above that tolerance. [Price, Dehal and Arkin, 2010](https://doi.org/10.1371/journal.pone.0009490) · [FastTree 2.2.0 source, SetAllLeafTopHits](https://github.com/morgannprice/fasttree/blob/29c5e62fbcd93230ee325f9c6a17b81f00e3c72a/FastTree.c#L7723-L7857)

Hoeffding's Theorem 2 applies to independent bounded summands. The proof applies it to one pair of rows at a time, then takes a union bound over the pairs. [Hoeffding, 1963](https://doi.org/10.1080/01621459.1963.10500830)

The repository review included the per-question catalogue, answer packages, cached open and closed PRs and refreshed all-state searches. PR 52 studies the rooted-triplet amalgamation algorithm called FastTree by Tazehkand et al. PR 26 includes a profile update identity. PR 1158 studies sparse starting trees. PRs 1160 and 1164 address progressive alignment and likelihood SPR search. None of those results applies to the original leaf initializer's worst-case count. [PR 52](https://github.com/vltanh/phylogenetics-open-questions/pull/52) · [PR 26](https://github.com/vltanh/phylogenetics-open-questions/pull/26) · [PR 1158](https://github.com/vltanh/phylogenetics-open-questions/pull/1158) · [PR 1160](https://github.com/vltanh/phylogenetics-open-questions/pull/1160) · [PR 1164](https://github.com/vltanh/phylogenetics-open-questions/pull/1164)

## Upstream replay

| Release | SHA-256 of C source |
| --- | --- |
| 1.0.0 | `45432d47950acdd2d468473f14307ecf78566507e0d94d6a2e955dee9d8e6458` |
| 1.0.5 | `343d0bbdcaa47867d7faced4d390291b0d5f03b85e2dcd21896777e30ca87b5b` |
| 1.1.0 | `993b0e24a6d35fab516919b3ff70492e8a3912ac5fdc69f41c1d3e5a33efa8a2` |
| 2.0.0 | `aacae5ee72fdd03dd227e5b452cc7cb8e2aff370bfe3560651c4efc50c235bdc` |
| 2.2.0 | `975202a6b74c9996af871404ff043bb2152edcbda539035662514bc12d1f3431` |

Build the unmodified 1.0.0 source with `gcc -O2 -o fasttree-v1 FastTree-1.0.0.c -lm` and the pinned 2.2.0 source with `gcc -O2 -DNO_SSE -o fasttree-v22 FastTree-2.2.0.c -lm`. Pass the resulting paths to `python checks/verify.py --fasttree-v1 PATH --fasttree-v22 PATH`. For each release the checker observes every leaf scanned on three Walsh alignments and the first seed accepting the designated recipient on three zero-recall alignments. The exact integer-score check separately compares all ranked hits and the inherited lists. The standalone archive runs the mathematical checks without an upstream binary.
