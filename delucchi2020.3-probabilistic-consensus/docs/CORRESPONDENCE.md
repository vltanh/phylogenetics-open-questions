# Paper–Lean correspondence

The library namespace is `StochasticConsensus`; literal tree declarations use
its `FourTaxon` subnamespace. The independent Palomar files replace the outer
namespace by `StochasticConsensusChallenge`.

| Paper | Lean | Content |
| --- | --- | --- |
| Definition before Theorem 3.1 | `Kernel`, `point` | Nonnegative real tables, total mass one, commutativity, exact diagonal, independent-call associativity |
| Lemma 2.1 | `joint_eigenvectors_complete` | Finite projection splitting without a diagonalization assumption |
| Lemma 2.2 | `convex_boolean_extreme`, `projection_mixture_support` | Positive weights in a Boolean average and rigidity of a projection mixture |
| Theorem 3.1 operator bridge | `left_product`, `left_idempotent`, `left_commute`, `left_injective` | Derived directly from the probability table |
| Theorem 3.1 | `kernel_is_deterministic`, `kernel_unique_output`, `meet_comm`, `meet_idem`, `meet_assoc` | Unique point-mass outputs and semilattice identities |
| Converse after Theorem 3.1 | `deterministicKernel`, `semilattice_kernel_exists` | Every deterministic semilattice supplies the stated stochastic kernel |
| Corollary 3.2 | `meet_neutral`, `meet_pareto`, `stochastic_obstruction_transfer` | Symmetry/features and an explicit deterministic obstruction transfer |
| Theorem 4.1 | `empirical_nonneg`, `empirical_total`, `empirical_unanimous`, `empirical_reindex`, `empirical_push`, `empirical_pareto` | Weighted empirical law, exact pushforward and unanimous features |
| Theorem 4.2 | `mass_aware_assoc` | Associative pooling with retained positive mass |
| Section 5 law definitions | `Law`, `Law.map`, `Law.uniform`, `Law.event` | Literal finite laws, pushforward, uniform sampling and event probabilities |
| Theorem 5.1 seed operation | `priorityOp_comm`, `priorityOp_idem`, `priorityOp_assoc`, `priorityOp_conservative` | Minimum transported by a permutation |
| Theorem 5.1 profile coherence | `priorityChoice_mem`, `priorityChoice_union` | Output is an input, and all grouping operations use the same seed |
| Theorem 5.1 law properties | `priorityLaw_unanimous`, `priorityLaw_pareto`, `priorityLaw_neutral` | Unanimity, every unanimous predicate and neutrality in law |
| Theorem 5.1 equivariance proof | `prioritySeedChange`, `priorityChoice_equivariant`, `Law.uniform_reindex` | A bijection of uniform seeds absorbs a state relabeling |
| Section 6 literal trees | `FourTaxon.HierarchyOn`, `BinaryOn`, `BinaryProfile`, `Displays`, `restrictTree`, `relabelTree` | Laminar clusters, binary input splits, triple display, restriction and relabeling |
| Section 6 law axioms | `FourTaxon.Method`, `ExactRestrictions`, `ParetoTriples` | Supported output laws, anonymity, neutrality, duplicate deletion, exact restriction and Pareto |
| Lemma 6.1 | `FourTaxon.displays_cover` | Every `bc|d` cluster witnesses `bc|a` or `ab|d` |
| Lemma 6.2 witness | `FourTaxon.full_valid`, `abc_valid`, `abdPair_valid`, `full_common_triple` | Literal binary inputs and their restricted profiles; common triple |
| Lemma 6.2 event bounds | `FourTaxon.abc_bound`, `abd_bound` | Profile-stabilizing taxon swaps force the one-third and one-half bounds |
| Theorem 6.3 | `FourTaxon.Within`, `WitnessRestrictionBounds`, `four_taxon_robust` | Eventwise total-variation bounds imply Pareto probability at most `5/6 + ε₁ + ε₂` |
| Corollary 6.4 | `FourTaxon.four_taxon_five_sixths`, `four_taxon_obstruction` | Exact restriction bound and contradiction to probability-one Pareto |
| Corollary 6.5 | `FourTaxon.four_taxon_one_twelfth` | At least one restriction-error bound is at least `1/12` |

## Fidelity and external mathematical input

The independent-call phylogenetic application uses Delucchi–Hoessly–Paolini
(2020), Lemma 2.9. Its `no_deterministic` hypothesis is explicit. That five-taxon
computation is not reproved. The new four-taxon obstruction has no such
hypothesis: it uses literal `Fin 4` cluster families and finite probability laws.

A hierarchy contains the full taxon set and all singleton clusters. An empty
sentinel is included uniformly so restriction is exactly image under
intersection; it cannot witness a triple. `BinaryOn` requires each nonsingleton
cluster to partition into two nonempty disjoint clusters. Input regularity and
Pareto axioms need only hold on binary profiles; output support allows all
hierarchies. The standard correspondence of these hierarchies with rooted
topological trees is background, while every operation and witness used in the
four-taxon proof is encoded literally.

`Within p q ε` means every event-probability difference has absolute value at
most `ε`. This is precisely the eventwise definition of a total-variation upper
bound on a finite space. No numerical error bound is assumed as a conclusion:
the restriction errors are explicit hypotheses, and the `5/6` and `1/12`
constants are derived.

The priority construction takes an arbitrary auxiliary linear order, available
on any finite set. Its formal grouping theorem works on nonempty sets of inputs;
a list is evaluated by its distinct-input set, making anonymity and duplicate
invariance immediate. The classical uniform-over-distinct-input marginal formula
is credited background and independently checked; the theorem's formal
neutrality and Pareto proofs do not assume that formula.

Exact restriction equality is stronger than the original DHP refinement
relation. The formal no-go does not claim to exclude a coupling supported on
that weaker relation. Nor is optimality of the `1/12` lower bound claimed.

## Submission and execution status

Challenge and Solution each import only `Mathlib`, and both use identical literal
definitions. The Solution concatenates all proof modules. The Challenge keeps
the same definitions and support lemmas but replaces exactly 36 target proof
bodies with intentional placeholders. `lean/scripts/sync_palomar.py --check`
checks these generated copies. The target headers and fully qualified names
are also checked against the Comparator and v0.4 metadata.

No Lean compilation or kernel replay has run. Source review and exact Python
checks are distinct from machine verification. No proof-library or Solution
admissions are permitted by the textual audit.
