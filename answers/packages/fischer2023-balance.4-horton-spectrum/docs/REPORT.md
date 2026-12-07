# Scope and verification

Fischer et al., Section 28.2, propose applying hydrological stream measurements to phylogenetic balance. Their Definition 4.1 requires a unique caterpillar minimum and a unique perfect-tree maximum at powers of two. A rooted full binary tree is treated up to exchange of children. [Tree Balance Indices](https://doi.org/10.1007/978-3-031-39800-1)

Chunikhina gives Shreve's exact profile count for planted binary plane trees. Removing the formal stem preserves the order counts. Orienting each internal node independently in a uniform leaf-labelled binary tree gives the uniform plane shape after erasing the labels, so normalizing the profile count by the Catalan total gives its PDA law. Hackl, Heuberger and Prodinger give individual and total branch statistics with leaf order zero and size measured in internal vertices. [Profile count](https://doi.org/10.1063/1.5048965) · [Register-function analysis](https://arxiv.org/abs/1612.07286)

The weighted classification uses the feasible profile inequalities and the equality cases of the highest order bounds. The signed optimum is an extremum over feasible next profile entries. The unordered moment recurrence weighs repeated daughter shapes by a doubled size and mark. The Yule recurrence uses conditional independence of the daughters at fixed ordered split sizes. Direct shape enumeration checks the first and second moments, signed extrema and perfect and caterpillar uniqueness conditions.

The Lean scope is the minimum number of leaves for each root order and the obstruction to either orientation of the first bifurcation ratio. The ratio proof uses a failure of the caterpillar minimum on four leaves and a nonperfect binary tree tying the negated maximum on eight leaves.
