# Paper and Lean correspondence

The paper and Lean use the same finite-set definitions. `Minimal` means inclusion-minimal,
all labels are fixed, and the family consists of the subsets between the supplied lower and
upper bounds satisfying the stated predicate. Empty universes and infeasible instances are
included. `core` takes the intersection inside the upper bound; it equals the upper bound
when the feasible family is empty.

| Paper | Formal statement | Proof route and boundary |
|---|---|---|
| Lemma 2.1 | `minimal_below` | Strong induction on a finite set; every strict descent reduces cardinality. |
| Theorem 2.2 | `core_feasible_iff_unique_minimal`, `core_property_iff_unique_minimal` | Unique minimal implies least by Lemma 2.1, hence equals the intersection. No closure property is assumed. |
| Corollary 2.3 | `minimal_unique_iff_forced` | A supplied minimal member is unique exactly when contained in the forced core. |
| Lemma 3.1 | `omission_iff`, `mem_core_iff_no_omission`, `equal_bounds_iff` | Direct equivalence of subsets of `U.erase e` with subsets of `U` omitting `e`; equal bounds give property membership. |
| Theorem 3.2 | `oracle_core_eq`, `core_query_count`, `classification_infeasible_iff`, `classification_unique_iff`, `classification_ambiguous_iff` | `OracleCorrect` specifies existence only. `coreQueries` has exactly one initial query plus one per optional element. One separate property-membership test is charged in the paper. |
| Theorem 3.3 | `prune_minimal`, `minimalOutput_correct`, `pruneWithCost_eq`, `minimalOutput_query_count` | Feasibility preserved; rejected omission queries remain infeasible after shrinking the upper bound. Counted recursion adds one query per list entry. |
| Theorem 3.4 | `second_minimal_output`, `distinct_minimals_incomparable`, `witness_query_bound` | The first minimal output has an unforced element when the core is infeasible. Exclude that element and repeat self-reduction. The two reductions are bounded by `q` each, giving `3q+1` including classification. |
| Corollary 4.1 | `cograph_core_iff_unique_minimal`, `cograph_classification_unique`, `cograph_minimalOutput_correct`, `cograph_second_minimal_output`, `cograph_query_bound` | Concrete canonical ordered edges and the literal absence of an induced P4. The oracle is the cograph existence oracle. |

The feasibility-only variants charge one additional query to `(K,K)`. Their correctness is
the definitional fact that the only set between equal bounds is that bound. The manuscript
also describes the established cograph existence recursion and derives a coarse runtime
for its implementation. The draft formalizes the reduction and oracle-call model; it does
not formalize the cited cograph-existence algorithm, Python execution, asymptotic runtime,
or a machine cost model.

## Verification level

- Mathematical proof and Lean sources reviewed at source level by the writing agent and
  root agent; no independent human review is claimed.
- No implementation or Solution theorem has a `sorry` or `admit` placeholder, and there
  are no custom axiom declarations.
- All 22 Palomar target signatures are generated literally from the proof modules.
- The independent Challenge imports only Mathlib, with copied definitions in the same
  namespace; the Solution imports the library.
- The exact Python checks are separate from the Lean draft.
- **No Lean compilation, compiled axiom audit, Comparator run, or NanoDa replay has been
  performed.** The commands are supplied for the next verification stage.
