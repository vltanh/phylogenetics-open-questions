# Reading the proofs

The [article](docs/paper.pdf) measures a path in units of the reciprocal gamma shape. In the equal-input part, lengths absorb the positive decay as well. The generator has mean substitution rate one before the random rate multiplier.

The [Challenge](lean/palomar/ReversibleGamma/Challenge.lean) states the targets in the namespace `ReversibleGammaChallenge`. The [Solution](lean/palomar/ReversibleGamma/Solution.lean) checks them against the library without importing the templates. [Defs](lean/ReversibleGamma/Defs.lean) defines the operators, pattern kernels, observations and rates.

| Mathematical step | Library results | Exact scope |
| :--- | :--- | :--- |
| Gamma transform and quartet expectation | [gamma_survival](lean/ReversibleGamma/Gamma.lean), [fourth_moment](lean/ReversibleGamma/Moment.lean) | A positive-shape density integrated on the positive half-line and a mass at zero. The pruning operator uses the same rate on each edge and a complete weighted orthonormal basis. |
| Common basis and inversion | [mode_overlap, pair_identification](lean/ReversibleGamma/Calibration.lean), [common_modes](lean/ReversibleGamma/Common.lean) | Equal conditional operators, possibly with different frames. The generator and distance are recovered using the stationary mean diagonal normalization. |
| Shape and invariant fraction | [readings_injective, spectral_rates](lean/ReversibleGamma/Analysis.lean), [grid_rates](lean/ReversibleGamma/Table.lean) | The overlapping path sums, expanding rectangles and proportional grid criteria allow different arguments in the competing law. |
| Pairwise identification | [pair_grid_identification, same_state_distance, same_state_witness](lean/ReversibleGamma/Pairs.lean) | Both orientations of the Chai and Housworth criterion. Completeness and constancy of all zero modes supply a positive mode at a chosen state. |
| Equal-input laws | [partitions_complete, forestLength_is_cut_sum, cumulative_is_connectivity](lean/ReversibleGamma/Cuts.lean), [tricolor_mixture](lean/ReversibleGamma/Tricolor.lean), [siteLaw_injective](lean/ReversibleGamma/Patterns.lean) | The site law colors the partition obtained by inverting the path union probabilities. A pairing absent from both candidates permits comparison with three colors. |
| Exceptional decays | [multiple_separation](lean/ReversibleGamma/Multiple.lean), [simple_separation](lean/ReversibleGamma/Simple.lean) | The pure and mixed equations are written for differences of transform values. The simple case uses a diagonalizing basis. |
| Three states | [tied_cherry](lean/ReversibleGamma/Configuration.lean), [ternary_rates](lean/ReversibleGamma/Ternary.lean) | The geometric disjunction applies to a single quartet. Rates are recovered from matching mixed observations in the common orientation, with the zero-coefficient cases explicit. |
| Sharpness | [tripod_collision, binary_collision](lean/ReversibleGamma/Obstruction.lean) | Equality of every cell in the expanded probability formulas. Extension to the triple marginals of stars uses marginalization on paper. |
| Separate composition | [separateLaw_injective, quartet_and_pairs](lean/ReversibleGamma/Invariant.lean) | The invariant composition is unique when its mass is positive. A fixed discordant entry per pair recovers the scaled distance matrix. |

The [formal audit](docs/REPORT.md) describes the representation steps and assembly left to the mathematical proof.
