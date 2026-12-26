# Paper and source correspondence

All names below are in namespace `SpeciesRemovalKernel`. The generator copies exact source signatures into the Challenge and Solution; `checks/prepare_submission.py --check` detects drift.

| Paper | Lean target | Exact scope |
|---|---|---|
| Lemma 1 | `variable_forces` | Arbitrary deletion set of size at most n; an MD-consistent variable block forces one literal deletion. |
| Lemma 2 | `clause_test` | Arbitrary retained set containing four anchors; a clause block is consistent exactly when a literal survives. |
| Theorem 3 | `gene_assignment_iff` | The actual whole gene tree after canonical assignment deletions tests the formula. |
| Theorem 4 | `feasible_iff` | Every feasible repair is its decoded assignment's deletion set, and that assignment satisfies the formula. |
| Corollary 5 | `exact_bijection` | Explicit equivalence between satisfying assignments and feasible repair sets. |
| Corollary 6 | `exact_repair_count` | Equality of the two solution counts. |
| Corollary 7 | `ordinary_tree_reduction` | Satisfiability is equivalent to a repair of tidied ordinary trees. |
| Theorem 8 | `no_polynomial_compression` | Compression contradiction with the external SAT lower bound and polynomial-time composition explicit. |

Three supporting submission targets are `taxon_count`, `reduction_parameter`, and `ordinary_species_valid`. They certify the exact parameter identities and the validity of the species construction.

## Model and complexity boundaries

`Defs.lean` contains only definitions. `Tree.Sep` is the usual branching-cut formulation of incomparable child LCA images. `Tree.MD` permits either an apparent duplication or a species separation at each surviving binary node. Temporary empty children record pruning; the library proves that tidying gene and species trees preserves this predicate.

The actual biological gadgets, background block, shared-anchor wrappers, original species construction, and repair map are expanded in the library. Gadget correctness is not assumed. The compression target language rejects malformed species inputs and requires full species and gene support; the reduction proves these properties.

The runtime predicate in the compression interface is explicit. The source proves correctness and polynomial output-length transfer. Standard closure of polynomial time under composition, the manuscript's polynomial construction accounting, Fortnow–Santhanam's SAT incompressibility theorem, and the classical #P-completeness of #SAT are identified background, not new Lean axioms. The formal counting target is the exact parsimonious identity; the #P classification then follows from the cited background.

The supplied source is uncompiled. Exact signature matching and admission scans do not establish elaboration or kernel acceptance.
