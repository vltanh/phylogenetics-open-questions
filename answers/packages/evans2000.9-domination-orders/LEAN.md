# Lean draft

The Lean project uses Lean v4.37.0-rc1 and locks Mathlib at commit 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 in the dependency manifest.

The definitions encode a finite rooted tree by indexed root-to-leaf edge paths. Identifiers are shared along common prefixes. The real-valued vertex label law in Definition 1 is a probability measure and is used independently on every nonroot vertex. The broadcast channel sums over independent edge flips, with a separate stochastic-matrix comparison for the two root states. The posterior hinge weights omit conditional probabilities at zero-mass observations by using the equivalent positive-part formula in the row likelihoods.

The seven statements in [Main.lean](lean/TreeDomination/Main.lean) have unfinished proofs.

| Statement | Unfinished steps |
| --- | --- |
| stringy_both | The finite path pruning argument and the two cited stringy-domination inputs |
| blackwell_iff_hinge | Conditional Jensen, even convex decision values, and finite convex separation |
| first_path | Conditioning the level-two no-hit probabilities and applying Cauchy–Schwarz |
| first_hinge_witnesses | Finite family likelihood reduction and the two algebraic crossings |
| first_incomparable | Applying the hinge criterion at both thresholds |
| mixed_depth_converse | The additional independent-flip kernel and the Bernoulli path witness |
| equal_depth_converse | The exact breakpoint computation, interpolation, and uniform-label path witness |

Compilation, elaboration, the kernel and the Palomar Comparator have been deferred. The source archive contains Challenge and Solution wrappers sharing these definitions. The Solution points to the current draft statements.
