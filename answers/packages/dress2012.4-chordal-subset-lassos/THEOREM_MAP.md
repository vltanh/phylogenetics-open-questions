# Paper and Lean correspondence

Namespace: `ChordalLassos`. Challenge namespace: `ChordalLassosChallenge`.

| Paper result | Lean declaration | Exact scope |
|---|---|---|
| Lemma 1, tree interpretation | `BinaryBranchSystem` | Structural interface; interpretation for ordinary trees is a hand proof |
| Lemma 2, cover transport | `cover_erase` | Proved from compatibility, singleton branch, coverage, and simpliciality |
| Theorem 3, cover/triplet equivalence | `chordal_cover_iff_triplet` | All finite active leaf sets in the branch model |
| Theorem 4, quartet step | `parent_quartets` | Derives either displayed quartet orientation from parent branch labels |
| Theorem 4, recursive shelling | `closure_extension` | Five known quartet pairs suffice for every newly added pair |
| Theorem 4, size calculation | `fresh_card` | Every fresh insertion adds exactly two distinct directed representatives |
| Theorem 4, tight construction | `tight_shelling` | Observed set, endpoints, no reverse duplicates, `2n−3` size, complete finite derivation closure |
| Proposition 5, single step | `quartet_value_forced` | Missing value forced against every symmetric four-point candidate |
| Proposition 5, full propagation | `complete_closure_unique` | Agreement propagates through finite derivations |
| Theorems 3–4, metric conclusion | `tight_distance_certificate` | Tight set determines all retained pair distances, with standard metric assumptions explicit |
| Proposition 7, signed perturbation | `opposite_attachment_invariance` | General cancellation identity; uniform graph realization is hand-proved |

Theorem 6's complexity analysis and implementation are not a Lean refinement theorem. The published coverage-necessity, minimum dimension bound, and final reconstruction of a graph tree from its full metric are outside the formal core. These distinctions appear in the paper, README, metadata, and submission instructions.

All ten Challenge statements are generated from the library theorem headers. Challenge imports only Mathlib and carries literal shared definitions. Solution imports the library and proves exactly the same headers. Its wrappers are not independent mathematical proofs; the substantive source proofs are in `Core.lean`, `Shelling.lean`, and `Metric.lean`.
