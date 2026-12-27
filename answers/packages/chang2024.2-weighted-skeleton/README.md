# Which reticulation-visible component graphs carry the total count?

[Chang and Fuchs, equation (3) and Section 5](https://doi.org/10.1007/s11538-024-01309-w) weight each possibly multifurcating tree-child component graph by its one-component expansions. The [fixed-profile count](../chang2024.3-multifurcating-counts/README.md) omits those reconstruction weights.

[Pons Viver, Sections 5 and 6](https://arxiv.org/abs/2611.32460v1) uses maximal binary tree-child refinements. In a normalized component skeleton with $\kappa$ reticulations on $n$ leaves, skeleton defect is $\delta=n-1-\kappa$. If the reconstructed network has $k$ reticulations, its total defect $3n-3-k$ is the sum of $\delta$, tree arity excess and the number of leaves with tree parents. The maximal-skeleton sector can contain nonbinary skeletons.

For the uniform leaf-labelled binary reticulation-visible model, Corollary 7.5 puts more than $1/30$ of the weight on skeleton defect zero. Theorem 7.6 bounds a positive exponential moment uniformly in $n$. Theorem 11.1 determines total growth with error $O(n^{2/3}\log^{2/3}(n+2))$ in the logarithm. Section 15 asks whether the sector ratio and defect law converge.

The [skeleton-law draft](../chang2024.2-skeleton-law/docs/paper.pdf) addresses the limiting ratios using the preprint's exact refinement and weighted word estimate. Its [finite checks](../chang2024.2-skeleton-law/check.py) include the rational inequalities from Corollary 7.5. The [Lean comparison results](../chang2024.2-skeleton-law/lean/SkeletonLaw/Concentration.lean) derive the fraction and tail bounds given the preprint's comparison and moment hypotheses. The preprint's Airy analysis and pressure estimate are separate source results.
