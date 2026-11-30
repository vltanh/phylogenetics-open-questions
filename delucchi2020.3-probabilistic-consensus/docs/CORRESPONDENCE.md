# Paper–Lean correspondence

All declarations are in namespace `StochasticConsensus`.

| Paper | Lean | Content |
| --- | --- | --- |
| Definition before Theorem 3.1 | `Kernel`, `point` | Nonnegative real tables, total mass one, commutativity, exact diagonal, independent-call associativity |
| Lemma 2.1 | `joint_eigenvectors_complete` | Finite projection splitting; no finite-dimensional or diagonalization assumption |
| Lemma 2.2 scalar step | `convex_boolean_extreme` | Positive weights in a Boolean average attaining 0/1 have that value |
| Lemma 2.2 | `projection_mixture_support` | Every positively weighted commuting projection equals the product |
| Theorem 3.1 operator bridge | `left_product`, `left_idempotent`, `left_commute`, `left_injective` | Derived directly from the probability table |
| Theorem 3.1 singleton output | `kernel_is_deterministic` | Every row is a point mass |
| Theorem 3.1 semilattice identities | `meet_comm`, `meet_idem`, `meet_assoc` | The extracted output operation has the three identities |
| Converse after Theorem 3.1 | `deterministicKernel`, `semilattice_kernel_exists` | Every deterministic semilattice supplies a stochastic kernel with exactly its point-mass outputs |
| Corollary 3.2 | `meet_neutral`, `meet_pareto`, `stochastic_obstruction_transfer` | Symmetry/features and a deterministic obstruction transfer |
| Theorem 4.1 | `empirical_nonneg`, `empirical_total`, `empirical_unanimous`, `empirical_reindex`, `empirical_push`, `empirical_pareto` | Weighted empirical law, exact restriction and unanimous features |
| Theorem 4.2 | `mass_aware_assoc` | Exact associativity of pooling with retained positive mass |

## External mathematical input

The phylogenetic application uses Delucchi–Hoessly–Paolini (2020), Lemma 2.9:
no regular associative rooted-tree binary consensus preserving unanimous rooted
triples exists on five or more taxa. The paper labels this an application of a
published theorem. The Lean transfer theorem states the corresponding
`no_deterministic` hypothesis explicitly. It does not claim to formalize their
five-taxon ILP certificate or the combinatorial encoding of all rooted trees.

The standard interpretation of rooted trees through their hierarchies and
resolved triples is also external. The numbered algebraic and finite-probability
statements themselves have direct proof drafts without source admissions.

## Execution status

No Lean compilation or kernel replay has been run. Source review and exact
Python checks are distinct from machine verification. Palomar Challenge holes
are intentional statement placeholders; the proof library and Solution must
contain no admissions.

The Palomar Challenge and Solution each import only `Mathlib` and use namespace
`StochasticConsensusChallenge`. The Solution is a literal concatenation of the
proof modules with that namespace substitution. The Challenge copies the same
definitions and 19 theorem headers; only their proof bodies are placeholders.
`lean/scripts/sync_palomar.py --check` checks the copies against the library.
