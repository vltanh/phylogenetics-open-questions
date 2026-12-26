# Sources and native scope

The original work describes the top-hit initializer in “Selecting the Best Join,” pp. 1644–1645. Its first \(2m\) candidates are ranked by the neighbor-joining criterion. It estimates a list only from a close enough neighbor and leaves the initialization bound open. The paper gives an empirical speed observation without quantifying over an input distribution. [Price, Dehal and Arkin, 2009](https://doi.org/10.1093/molbev/msp077)

The author's release source supplies the exact close-distance, coverage and seed-order tests that the paper summarizes. In both 1.0.0 and 1.0.5, `SetAllLeafTopHits` tests the gate with default multiplier 0.75. `CompareSeeds`, `SetBestHit`, `SortSaveBestHits`, `TransferBestHits`, `SetCriterion` and `SeqDist` specify the order and evaluations. `SetBestHit` includes the self entry in the full list, and `SortSaveBestHits` omits it from the saved list. In 1.0.0, the leaf-site loop is in `SeqDist`. Versions 1.1.0 and 2.0.0 use the logarithmic multiplier. [1.0.0](https://microbesonline.org/fasttree/FastTree-1.0.0.c) · [1.0.5](https://microbesonline.org/fasttree/FastTree-1.0.5.c) · [1.1.0](https://microbesonline.org/fasttree/FastTree-1.1.0.c) · [2.0.0](https://microbesonline.org/fasttree/FastTree-2.0.0.c)

The 2010 article's Discussion, p. 6, gives the guide-phase scaling for FastTree 2.0 and reports the improved 2.1 scaling and simulation scope. The corresponding close-gated 2.0 default admits all-scan inputs. FastTree 2.2.0 still uses the gate in its default mode. Its `-fastest` flag allows certain transfers despite a failed close test. The 2.2.0 initializer tests the first candidates of the raw ranking instead of the saved nonself list. It also treats distances below \(10^{-6}\) with equal full coverage as identical. The full-scan witnesses have all distances above that tolerance. [Price, Dehal and Arkin, 2010](https://doi.org/10.1371/journal.pone.0009490) · [FastTree 2.2.0 source, SetAllLeafTopHits](https://github.com/morgannprice/fasttree/blob/29c5e62fbcd93230ee325f9c6a17b81f00e3c72a/FastTree.c#L7723-L7857)

Hoeffding's Theorem 2 applies to independent bounded summands. The proof applies it to one pair of rows at a time, then takes a union bound over the pairs. [Hoeffding, 1963](https://doi.org/10.1080/01621459.1963.10500830)


## Upstream replay

| Release | SHA-256 of C source |
| --- | --- |
| 1.0.0 | `45432d47950acdd2d468473f14307ecf78566507e0d94d6a2e955dee9d8e6458` |
| 1.0.5 | `343d0bbdcaa47867d7faced4d390291b0d5f03b85e2dcd21896777e30ca87b5b` |
| 1.1.0 | `993b0e24a6d35fab516919b3ff70492e8a3912ac5fdc69f41c1d3e5a33efa8a2` |
| 2.0.0 | `aacae5ee72fdd03dd227e5b452cc7cb8e2aff370bfe3560651c4efc50c235bdc` |
| 2.2.0 | `975202a6b74c9996af871404ff043bb2152edcbda539035662514bc12d1f3431` |

Build the unmodified 1.0.0 source with `gcc -O2 -o fasttree-v1 FastTree-1.0.0.c -lm` and the pinned 2.2.0 source with `gcc -O2 -DNO_SSE -o fasttree-v22 FastTree-2.2.0.c -lm`. Pass the resulting paths to `python checks/verify.py --fasttree-v1 PATH --fasttree-v22 PATH`. The executable replay observes all full scans on the Walsh alignments and observes the designated acceptance on the zero-recall inputs. The exact rank oracle checks the inherited lists and the recipient's unrestricted ranking.

Run `python checks/native_v1.py PATH_TO_1_0_0_SOURCE UNUSED_SCRATCH_DIRECTORY` for the historical call count and accepted list replay. The diagnostic copy reads the existing `seqOps` counter around the initializer and prints its stored lists. Verbosity three skips the original extra verification scans at higher verbosity. The instrumented replay exercises grouped, Walsh, short nonpower and zero-recall alignments.
