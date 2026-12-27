# Result and verification

`muscle5.2` is Partial. The objective is the probability that a fresh cycle of guide variants introduces any previously unseen position-defined column under the recorded finite seed law. The adaptive rule bounds the probability of false certification by `δ`. Complete uncapped runs terminate because every failed epoch strictly enlarges the catalogue in a finite column universe. [Source question, Methods](https://doi.org/10.1038/s41467-022-34630-w)

The independent mathematical review checked the finite product pass probability, the union risk over a whole guide cycle, adaptive error spending, and the complete-epoch termination argument. It also checked the ordered alignment construction and the singleton/doubleton and median-width examples. Those examples concern distributions of valid alignments. Realization by the MUSCLE perturbation map remains open. [Manuscript](docs/paper.pdf)

The pinned Lean build and package-wide standard-axiom audit pass. Comparator accepts the scoped Solution and its construction helpers in Lean, NanoDa and verified Con-Ron. The extracted archive passes the standalone build, axiom audit, source synchronization and exact executable checks. [Paper and Lean correspondence](docs/paper-lean-map.json)

Exact finite-model checks and the fake-engine integration exercise the frozen catalogue, cache multiplicity, resource limits and input integrity. The official MUSCLE 5.3 integration checks the wrapper and its parser on short example sequences. The runtime guarantee assumes that the recorded executable is deterministic for fixed input, options and seed, and that external seed draws are independent and uniform. The Python implementation and the engine are outside the Lean model. [Exact results](checks/verification.json) · [MUSCLE release](checks/muscle53-release.json)

Biological correctness, posterior calibration, complete support discovery, and optimal sampling cost remain open for this objective. The same statistical guarantee applies to the specific generator, guide strata, and seed law recorded by a run.
