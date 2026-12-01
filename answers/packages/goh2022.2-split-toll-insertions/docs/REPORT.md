# Source and mathematical scope

Goh, Fuchs and Zhang ask in §5, p. 13 whether the tree enumeration proof of §4 works for further balance indices. Theorem 6 and equations (16)–(18) attach the newest distinct label to each of the 2n−1 incoming edges, including the stem. The paper names an earlier total cophenetic application. Here the same per-edge sum extends to every additive score on sibling clade sizes, including the quadratic Colless index and Rogers’ unequal-split count. Every symmetric polynomial score additionally has an explicit conditional growth formula. [Original paper](https://web.math.nccu.edu.tw/mfuchs/Sackin-Colless-final.pdf)

Bartoszek et al., Theorem 5(a), give the unconditional mean of the quadratic Colless index on the same uniform labelled binary trees. Their proof in Appendix A.2 conditions on a root split. The conditional expectation from an arbitrary prescribed seed, spectral calculation for all symmetric polynomial scores and quartic specialization are the proposed new contributions. [Bartoszek et al.](https://doi.org/10.1016/j.mbs.2020.108503)

The catalogue already has unconditional and conditional Colless packages for Fischer’s questions 22 and 23. PR 633 evaluates moments of separable split scores under Yule and PDA via root splits and convolution. It does not take an arbitrary starting tree and compute the response to uniform edge insertion. The original question ID and equivalent split-score language were searched across draft and PR indexes and live open and closed PRs. [PR 633](https://github.com/vltanh/phylogenetics-open-questions/pull/633)

## Lean statement mapping

| Statement | Implementation declaration | Interpretation |
| --- | --- | --- |
| Number of insertion positions | number_of_insertions | One occurrence per old vertex, including the root. |
| Theorem 1 | one_step | A sum over the insertion list equals the old score times 2n−1 plus the score of the transformed state. |
| Theorem 2 | spectral_resolution | Degree is bounded by a triangular monomial expansion. Each projection lies in the same space, is an eigencomponent, and their sum is the original state. |
| Theorem 2 | conditional_mean | The growth chain averages the whole list at each step. Steps start at zero and the final leaf count is the initial leaf count plus the number of steps. |
| Corollary 3 | power_means | One-leaf seed and all nonnegative step counts; both coefficient lists are explicit. |

The Lean type retains an order of the two children to list distinct insertion positions. Symmetric scores forget this order. Placing the new leaf on the right at its new parent chooses one embedding, and labels can be restored in insertion order. Equal unlabelled descendants reached from different positions remain separate list entries. A full proof still needs the bridge from these representatives to the uniform distinct-label law, the split counting identity, the polynomial filtration and its spectral projections. All five listed declarations contain a proof placeholder. No compilation or independent semantic review is claimed.
