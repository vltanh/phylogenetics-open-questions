# Source comparison and remaining work

Jens Gramm, *Fixed-Parameter Algorithms for the Consensus Analysis of Genomic Data* (2003), §5.3, Question 2, p. 84, replaces Hamming distance by insertions, deletions and substitutions and keeps the alphabet size constant. The bound is on the maximum distance to **each** input, with $d$ as the only parameter in the question. The surrounding Hamming definition uses equal-length input strings. The pair-alignment results apply to any lengths, and the three-symbol lower bound uses equal lengths. [Original thesis](https://d-nb.info/973911271/34)

- Nicolas and Rivals already describe finding a center for a pair from a shortest edit path, pp. 393–394, and prove hardness parameterized by the number of input strings in §2.1. The present characterization recovers every center of a tight pair, with the exact split between its two radii. [Nicolas and Rivals](https://doi.org/10.1016/j.jda.2004.08.015)
- Theorem 3 of the authors' open version of Maji and Izumi lists all centers of equal-length inputs in $O((3^d(d+2))^k dk|\Sigma|n+Mn)$, with $M$ the output count. Its preprocessing and finding algorithm depend exponentially on the number of input strings $k$. It already allows output-linear listing for a single pair after preprocessing. The new search uses pair alignment ambiguity in place of the number of constraints. [Published work](https://doi.org/10.1007/978-3-319-26626-8_57) · [Authors' workshop text, pp. 88–95](https://tk-www.elcom.nitech.ac.jp/WTCS2015/WTCS2015_Proceedings.pdf#page=89)
- Hoppenworth et al. state a radius-only FPT bound in their introduction, p. 61:3. References [11] and [26] analyze Hamming balls. Reference [37] is Maji and Izumi's algorithm for the combined parameters. Hoppenworth et al.'s own lower bound is in the number and length of the words and does not bound the reduction's radius by the parameter. [Hoppenworth et al.](https://doi.org/10.4230/LIPIcs.ESA.2020.61) · [Boucher and Omar](https://doi.org/10.1109/TCBB.2012.84) · [Hufsky et al.](https://doi.org/10.1186/1471-2105-12-106)
- Bulteau et al., Theorem 1, give fixed-parameter tractability in the maximum deletion deficit for LCS. A center of length exactly $L-d$ for inputs of length $L$ using radius $d$ is a common subsequence because the length lower bound spends the entire budget on deletions. Their conclusion explicitly separates mixed edits and restates the radius question. [Bulteau et al., Theorem 1 and §3, p. 6:10](https://doi.org/10.4230/LIPIcs.CPM.2022.6)

Repository and all-state PR searches included the exact question ID, the title “Closest String,” and the equivalent “Center String” name. The attempt note of the Pevzner one-letter star-hardness package mentioned this question, but established no result about its radius. [Earlier attempt](../pevzner1992.2-one-letter-star-hardness/ATTEMPTS.md)

## Failed shortcuts

A shortcut that retains only optimal alignments greedily matching a shared first letter can miss a midpoint. For the pair `0` and `010`, the common radius-one word `10` requires using the final zero of the longer word for the first word's zero. Matching the initial zeros would make every blend start with zero.

Enumerating all distinct midpoints also fails to give a radius-only FPT running time, even for a tight pair of equal-length words over three symbols. The construction in Theorem 5 proves a polynomial output exponent growing with the radius. A symbolic representation that tests all the remaining balls without listing the pair's midpoints, or a hardness reduction for the decision version, remains open.

## Lean proof work

| Declaration | Remaining proof |
| --- | --- |
| `editDistance_le_iff` | Exhibit a deletion/insertion alignment and prove the attained-minimum bridge for natural costs. |
| `tight_blend` | Synchronize the two alignments at the middle row, show all column slack vanishes and prove the converse via the two projected costs. |
| `slack_blend` | Establish the ordered projections and the bound on middle-row edits by summed column slack. |
| `tight_search_complete` | Use the tight-pair equivalence and symmetry to express exact feasibility after filtering other inputs. |
| `binary_midpoints` | Prove block decoding, length bounds and the deletion witnesses. |
| `equal_length_midpoints` | Prove an optimal alignment hits the separator, then count the nonseparator letters before and after the shared match and prove injectivity. |

The Python tests check completeness on 1,395 pair/radius cases (including exact identification for 238 tight pairs), decision on 4,095 triple/radius/pair cases and all 1,530 explicitly constructed small binary and ternary midpoints. These are finite checks. No statement elaboration, proof fidelity or kernel assessment is claimed.
