# Proof guide

[Paper](paper.pdf) · [Theorem map](theorem-map.tsv) · [Machine-readable targets](../checks/target-map.json) · [Verification](../SUBMISSION.md)

The proofs use the namespace `GeneratorGrowth`. The [Challenge](../lean/palomar/GeneratorGrowth/Challenge.lean) imports [Defs](../lean/GeneratorGrowth/Defs.lean) and [BridgeDefs](../lean/GeneratorGrowth/BridgeDefs.lean). These define multiplicity matrices, the isomorphism quotient, ordered slots, matching graphs, terminal branches and signed weights. The [Solution](../lean/palomar/GeneratorGrowth/Solution.lean) applies the proof library to the same statements in `GeneratorGrowthChallenge`.

## Growth

* `Graphs` uses strict ranks and walks avoiding a deleted vertex. The degree balance and exclusion of ordinary leaves justify summing the counts of `SourceClass (Fin n) k` for `n < 3*k`. `Lower` transports this quotient across any vertex bijection.
* `Ordered` lifts each multiplicity matrix to outgoing slots. A slot-preserving symmetry fixes every vertex by reachability, so each ordered class has all its distinct labellings. `FiniteCounting` and `Ports` encode the ordered graph by prescribed target fibres. `Sharpen` counts the independent fibre permutations and records the root, hybrid set and hybrid types. The degree equations force the size of the sink subset. The weighted sum `sink_upper` gives `sink_power`, `factorial_envelope` and `generator_ceiling`. Dropping the sink constraint yields `binomial_upper` and `sharp_upper`.
* `Caterpillars` verifies the matching construction at `k = q+2`, including connectivity after each deletion. `MatchingIso` bounds the collisions by allowing stem exchange and independent terminal swaps. `Lower` counts the fibres of the actual quotient map.
* `Growth` uses the Stirling lower estimate in Mathlib. It proves the explicit logarithmic bounds, the linear error in Big O notation and the limit of the ratio.

## Exact enumeration

* `Bridge` uses total degree at most three to extract a branch at a cut vertex. Distinct minimal branches are disjoint. The alternating sum marks subsets of orbits, so a symmetry exchanging entire branches incurs a single negative sign when that orbit is marked.
* `Terminal` restricts a branch to its induced graph. Descents from the entry head force the root condition. Proper subbranches correspond to obstructions to biconnectivity inside the branch.
* `Burnside` counts labelled graphs weighted by their stabilizers, removes the graphs with cuts by cancellation and proves `generator_signed`. The formula ranges over candidates of every admissible size and all their vertex automorphisms.
* `Symmetry` counts component isomorphism choices by a product and proves the power-of-two restriction on vertex cycles. `GeneratorGrowth.batch_weight` in `Bridge` is the alternating subset identity used in ordering the cycles.

The paper's final section derives the cycle substitution recurrence, the state transitions and the bit complexity. Lean covers their numbered mathematical ingredients. The recurrence derivation, the programs and their numerical outputs are outside the verification claim.

## Reproduction

[generate_palomar.py](../checks/generate_palomar.py) reads the library signatures and target list. The [audit](../lean/scripts/Audit.lean) checks dependencies of project declarations and extracts proof references through helper declarations. [check_routes.py](../checks/check_routes.py) compares these with the direct cross-references in each numbered proof. [check_package.py](../checks/check_package.py) checks the exports, metadata, permitted axioms, module coverage, pins and map. Run the audit before checking the routes.
