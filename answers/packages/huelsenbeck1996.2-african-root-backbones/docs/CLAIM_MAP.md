# Lean claim map

| Manuscript scope | Lean declaration | Hypotheses and conclusion |
| --- | --- | --- |
| Penny's binary-tree criterion | `AfricanRootBackbones.penny_pattern_iff_depth` | The two target-free side branches are equivalent to target MRCA depth at least two. |
| Witness indexing | `AfricanRootBackbones.witness_lists_eq`, `AfricanRootBackbones.witness_count` | Ordered distinct witnesses in the complement have the specified length and falling-factorial count. |
| Theorem 1 | `AfricanRootBackbones.depth_iff_backbone` | A valid rooted binary tree satisfies the depth threshold exactly when it displays a generated witness backbone after restriction. |
| Fixed-outgroup encoding | `AfricanRootBackbones.backbone_iff_splits` | For the induced ingroup tree, clades opposite the designated outgroup encode the required backbone splits. |
| Proposition 2 | `AfricanRootBackbones.no_single_clade` | The four-tip depth-two criterion differs from every single clade condition and its complement. |
| Finite profile identity | `AfricanRootBackbones.constrained_profile` | For a finite nonempty feasible space and real-valued topology scores, the constrained supremum equals the supremum over the nonempty witness classes. |
| Unrestricted geographic assignments | `AfricanRootBackbones.unconstrained_geography` | Each tree with at least two distinct tips permits the specified root state and the supplied tip states when internal assignments are unrestricted. |

The profile identity takes per-topology scores as input. The manuscript describes outgroup placement, Newick input and the parametric bootstrap workflow. Accurate likelihood optimization and composite-null calibration are separate statistical requirements.
