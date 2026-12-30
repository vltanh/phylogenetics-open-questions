# Source question and interpretation

[Allman, Degnan and Rhodes](https://jarhodesuaf.github.io/papers/STARandGeneralizations.pdf) discuss unusual numbers of individuals at a locus in Section 4, pp. 57–58. In the example, the other loci each sample one individual per species. The source worries that full-tree numbering may overemphasize relationships and that scalar downweighting may suppress useful information.

The estimator targets the expected matrix under ordinary one-representative STAR. Each species contributes a single selected lineage. In [Kingman’s coalescent](https://doi.org/10.1016/0304-4149(82)90011-4) the marked partition has the same pairwise merger rates after the unmarked individuals are discarded. The [manuscript](paper.pdf) applies that property within each species population. Theorem 3.2 of the STAR paper gives the ultrametric fit of the resulting expectation. The full-tree averaging method studied there has consistency guarantees under fixed or repeated schemes. The [unrooted STAR paper](https://jarhodesuaf.github.io/papers/USTAR_consist_TCBB.pdf) treats the averaging order in Section 6.

## Different meanings of bias

Pruning and averaging preserves the expected ordinary matrix, and equal weighting minimizes worst-case contrast risk over unknown variance savings. The proof compares weights on the corrected matrix. The randomized option preserves the whole ordinary output distribution, including any finite-sample shape preferences it has. The two procedures can select different trees on the same input.

In the symmetric species quartet ((A,B),(C,D)), let x be the probability of no merger for a pair on either internal branch and u the survival probability of the duplicate A lineages on their pendant branch. With two individuals in A, the expected full-tree entry CD exceeds AB by u(1−x)²(5x²+6x+12)/18. The ordinary AB and CD entries are equal and strictly below AC. Matching the ordinary expectation by an affine transformation would require a zero slope, which then fails at AC. For r ≥ 2 individuals from A, x < 1/(12r+16) suffices for the same obstruction. This does not imply inconsistent topology estimation from full-tree distances.

The [proof map](FORMALIZATION.md) describes the bridge from restricted trees to finite laws. In the coalescent application the stochastic model, duration calculations and ordinary STAR fitting result are external inputs. The exact [merger-history calculation](../checks/verify_coalescent.py) provides a separate check of the population example.
