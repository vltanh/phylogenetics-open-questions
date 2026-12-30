# Scope of the Lean proofs

[Sampling](../lean/MixedTopology/Sampling.lean) proves the stop and pair identities, finite-law operations, the duplication mixture and the sign criterion. The [paper](paper.pdf) supplies the forest recursion, the restriction to tracked lineages, the assignment probabilities and the historical interpretation of the exit marks.

[Rates](../lean/MixedTopology/Rates.lean) proves the mass and dominance bounds. [Pulse](../lean/MixedTopology/Pulse.lean) recovers the active replacement probability and the input vector from consecutive panels. [Stability](../lean/MixedTopology/Stability.lean) bounds the loss of separation in maximum norm. The nonnegative matrix is specified by its row sums. The paper constructs it from donor substitutions.

[Identify](../lean/MixedTopology/Identify.lean) separates orientations, then parameters when the positive spans agree and include one and two. The paper derives clades from orientations and the available spans from tree height. [Quartet](../lean/MixedTopology/Quartet.lean) inverts a scalar recurrence with supplied input sequence and proves strict monotonicity of the crossed probability at fixed unit-span amplitude. The paper derives that probability and the input sequence from the quartets and triples. [Limit](../lean/MixedTopology/Limit.lean) exhibits parameters that agree on all unit-span triple panels.

[Posterior](../lean/MixedTopology/Posterior.lean) proves the finite normalization, balance and score comparison, with product sums. [Risk](../lean/MixedTopology/Risk.lean) bounds the probability that one specified competing score ties or wins. The paper applies the bound to paired panels and sums over competitors. The family-level posterior moments are computed by [rational enumeration](../checks/mixed.py) outside Lean.

The [map](theorem-map.tsv) pairs the numbered statements with their exports. The [independent tests](../checks/verify.py) compute projected triple frequencies by common ancestor depth, recover parameters using a maximum coordinate and linear elimination, distinguish crossed quartets and compare event weights against direct enumeration of joint histories.
