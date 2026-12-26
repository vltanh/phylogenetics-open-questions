# Result status

**Partial — question `muscle5.2`.**

The paper and implementation fully specify and solve one convergence objective: bounded probability that a fresh four-guide cycle under a fixed finite positive-seed law introduces any previously unseen position-defined column. The adaptive certificate has total false-certification probability at most δ, and complete uncapped execution terminates on the finite column universe.

This does not settle every meaning of “sufficient diversity” in the original question. The following remain outside the claim:

- Biological correctness, posterior calibration, and robustness of all downstream inferences.
- Complete support enumeration or bounds on the number of unobserved columns.
- Coverage under seed distributions or generator versions different from those recorded.
- Proof that MUSCLE’s actual perturbation map realizes the valid-alignment shortcut counterexamples.
- Optimal sample complexity or a guarantee of fewer replicates than a fixed allocation.
- A formally verified Python implementation, operating-system randomness, or MUSCLE engine.
- Lean elaboration and kernel verification; this is a source-reviewed proof draft, as requested.

The mathematical and implementation boundaries are explicit throughout the manuscript and metadata. The classical statistical ingredients and prior alignment convergence work are credited. Publication priority and human review are outstanding.
