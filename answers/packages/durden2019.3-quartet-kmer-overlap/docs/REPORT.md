# Model provenance and scope

[Durden and Sullivant](https://arxiv.org/abs/1705.06993) give the coalescent expectation for the Jukes–Cantor mutation model in Corollary 2.3. Equation (2) uses x = exp(−4t/3) for path length t in substitution units and θ = μN for a common positive population parameter. Their path convention makes x the product of edge fidelities. The quartet domain before Example 2.4 is (0,1]⁵ × (0,∞). The [manuscript](paper.pdf) works in its strict interior for the competing fits, using the star boundary only to evaluate derivatives.

Definition 4.1 in the [published article](https://doi.org/10.1007/s11538-018-0399-1) requires every intersection for distinct binary trees to have dimension strictly below both image dimensions. The question just before Proposition 4.4 concerns topology when n = 4 and k ≥ 2. Local identifiability of numerical parameters on a fixed tree cannot exclude overlap across trees. The dimension argument in [Lean](../lean/QuartetKmer/Dimension.lean) uses the original sequence-length factor and source domain. It produces a common open subset in the ambient observation space, so the strict inequality fails.

For k = 1 and for known θ the separation proof assumes positive internal length. At zero internal length the star is shared. The overlapping fits at k ≥ 2 use different population parameters. Each competing parameter is common to all pairs of its own tree. Section 5 of the source studies observations at multiple word lengths.

[Fan, Legried and Roch](https://doi.org/10.1214/22-aap1805) study long-sequence statistical consistency under a two-state model with k-mer counts as data. The quartet obstruction here concerns equal expectations under the four-state model. It gives no equality of count distributions.
