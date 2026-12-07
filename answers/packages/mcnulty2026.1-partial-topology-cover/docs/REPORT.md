# Review of bipartition covers with partial species topologies

## Source scope

[McNulty, arXiv v2](https://arxiv.org/pdf/2604.09509v2), Sections 3.3 and 4, asks how partial knowledge of the species topology can sharpen finite-sample cover guarantees. Lemma 2.1 bounds the sorted split descendant counts by caterpillar ranks. Lemma 2.8 gives a worst-case balanced reference for stem completion at a fixed number of leaves and minimum length. Theorem 2.9 uses a union bound over the independent-locus miss probabilities. [Uricchio, Warnow and Rosenberg, Lemma 1](https://doi.org/10.1186/s12859-016-1266-4) give the within-edge completion event and derive the earlier topology-free budget.

[Mehta, Bryant and Rosenberg](https://pmc.ncbi.nlm.nih.gov/articles/PMC4961160/) calculate monophyly and reciprocal monophyly for a specified species tree. [Allman, Degnan and Rhodes](https://doi.org/10.1007/s11538-017-0363-5) treat exact unrooted split probabilities. Those quantities include genealogies in which the lineages of a species clade coalesce only after they leave its stem. The reviewed guarantee uses within-edge witnesses and covers all nontrivial splits of each admissible refinement.

## Mathematical and executable evidence

A Kingman exit count is stochastically nondecreasing in its entering count and nonincreasing in its edge length. Independent edge quantiles give a joint coupling for each locus. Completion is decreasing in each quantile variable, and the same direction is preserved under unions over witnesses and loci and intersections over splits. Finite breakpoints give an exact independent-coordinate representation for these events, so positive association applies even when the target clades are nested. A split shared by the two nontrivial root daughters can be witnessed in either of two independent populations. This contributes one factor from their joint miss probability.

For any block of splits, inclusion-exclusion uses the one-locus probability of missing the selected witnesses, raised to the number of independent loci. Filtering out count one on each forbidden edge preserves exactly the partial assignments that miss those witnesses. Positive association allows the block probabilities to be multiplied. Coarsening can only raise the guaranteed probability.

The refinement search retains the exit-count distribution jointly with each subtree's internal product. Convolution with the sister law and the monotone exit kernel preserve stochastic order. The paired root factor and the single-edge factors are monotone in the completion probabilities. Replacing a profile by one with larger exit count and smaller internal product is therefore adverse in every context. Taking the minimum after exploring compatible subset splits gives a bound for all refinements. Coupling each refinement with its lower edge lengths proves the length guarantee.

The [exact checks](../checks/verify.py) compare the count kernel to McNulty's spectral expression, the block probabilities to enumerated witness masks, and the refinement search to explicit binary trees. The six-taxon rational calculation confirms the strict improvement using known root clades. [Recorded results](../checks/results.json)

## Lean scope

[Verified.lean](../lean/PartialCover/Verified.lean) proves finite Harris association using the four-functions inequality, finite block inclusion-exclusion and independent-locus powers, the strict product improvement, monotonicity of the count recursion, and stochastic-order preservation after merging child counts and applying the exit kernel. It also verifies the paired-root algebra, the abstract frontier dominance criterion, and the four- versus five-locus arithmetic comparison. The MSC count and witness coupling, the dynamic program's enumeration over binary refinements, and the interpretation as a gene-tree cover bound are manuscript results.

The [frozen PR source](https://github.com/vltanh/phylogenetics-open-questions/tree/f7e5e7f0bb8fee9dfe1dc5e31821991268a344cc/answers/packages/mcnulty2026.1-partial-topology-cover) includes an archive and unfinished Lean proofs. Its pinned build fails to infer a finite instance for the dependent product of coordinate spaces in the Challenge and Solution. The [kernel audit](../lean/scripts/Audit.lean) covers the declarations in this package.
