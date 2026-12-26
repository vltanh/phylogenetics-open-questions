# Prior work and remaining proofs

Gramm asks whether the PTAS of his reference [106] can be improved to an EPTAS. The relevant model is Jaitly et al.'s RTRH, with one repeat copied per event at word boundaries. In §1 their solution is an ordered full binary tree with the input words at its leaves and every node labeled by a word of the same prescribed length. Its objective is the sum of the label distances over the edges. Their Theorem 3 precomputes over subsets of $r$ leaves and analyzes the second lifting step in $O(n^{2r+1})$ time. Since $r$ depends on the requested approximation ratio, this bound supplies a PTAS. It gives no accuracy-independent exponent. [Gramm, §10.1.3, p. 175](https://d-nb.info/973911271/34) · [Jaitly et al., §§1 and 4, Theorem 3](https://doi.org/10.1016/S0022-0000(02)00006-5)

Cost-parameter tractability follows from the bounded number of consecutive runs and a banded exact alignment at fixed label length. The integer-score implication goes from EPTAS to cost FPT. A growing score outside the low-cost regime still prevents the new exact algorithm from giving a scheme with arbitrary accuracy on all inputs. In comparing later papers, Chen and Wang's 2-DHR permits blocks of two adjacent repeats and guarantees $2.5+\epsilon$. Results about number of events, block sizes, pairwise OLS, and distance between input strings solve different models. [Chen and Wang, §1.2](https://doi.org/10.1109/TCBB.2008.122) · [Related repository PR on event count and block size](https://github.com/vltanh/phylogenetics-open-questions/pull/1119)

An all-state search for the stable ID and title found no answered PR for this ID. The exact edit proof requires genuine metric, additive alignment scores with positive costs for unequal entries. Trying to bound the number of distinct words alone leaves arbitrarily many repeated, separated occurrences and loses the mandated leaf order. Deleting only within consecutive equal runs avoids that issue. A leaf-only band allows ancestral words of unrestricted length, whereas the model in §1 prescribes their length. The proof tracks prefixes at internal vertices as well.

The finite Python replay checks 212 labeled input and metric cases, including repeats separated by a different word, four and five leaves, and an example with different Hamming and edit optima. The reference optimizer enumerates the full internal word space and optimizes over leaf intervals without using run compression or a band.

| Declaration | Unfinished library proof |
| --- | --- |
| `run_preserves_budget` | Prove safe pruning, unary suppression, and zero-cost grafting of ordered histories. |
| `run_count_bound` | Prove the contour bound and count consecutive unequal words. |
| `glue_alignments` | Synchronize optimal edge alignments and prove the reverse bound by pair projection. |
| `profile_in_band` | Charge each unequal prefix increment to a positive-cost column. |
| `banded_search_exact` | Combine the run and profile results at fixed word length. |
| `hamming_search_exact` | Establish the metric properties on the equal-length word space and apply run reduction. |

The arithmetic-operation bound and implementation are outside Lean. No Lean elaboration, kernel verification, or independent mathematical assessment is claimed.
