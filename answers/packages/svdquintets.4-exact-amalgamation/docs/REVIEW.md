# Verification and fidelity record

Status **Claimed**. The November 30, 2026 integration review checked all 17 Lean statements with the pinned build, enforcing axiom audit, and sandboxed default-kernel Comparator. No independent human review or external Palomar submission is claimed.

## Mathematical review

Parallel agents developed actual-tree locality and the constrained recurrence, independently reviewed the finite quartet algebra, and checked source APIs against pinned Mathlib. A separate reviewer checked the recurrence, actual graph semantics, and package dependency closure. Root review checked the objective, index order, counterexample, complexity qualifications, tests and manuscript. The subsequent build and Comparator results are recorded below.

The four numbered paper claims correspond to these 17 submission targets:

| Paper result | Target names |
| --- | --- |
| Theorem 1 | `quintet_locality`, `weighted_quintet_locality`, `anchored_score_of_valid` |
| Theorem 2 | `dp_feasible_iff`, `dp_optimal`, `anchored_dp_optimal` |
| Theorem 3 | `incidence_semantics`, `representable_iff_balanced`, `transfer_inverse`, `incidence_rank`, `transfer_blockShift`, `exists_nonnegative_shift` |
| Theorem 4 | `counterexample_nonnegative`, `counterexample_direct_optimum`, `counterexample_expanded_values`, `counterexample_expanded_unique`, `counterexample_no_positive_approximation` |

The implementation proves pruning and suppression on actual ordered rooted trees. Display is defined by the two quintet cherry splits. A proved completeness lemma reduces the five-leaf identity to all 1,680 ordered representatives, and the unrestricted result follows by pruning preservation. The kernel checks each root split separately. A multiset of ordered representatives avoids deduplicating intermediate trees, and each check filters for counterexamples and proves the resulting multiset empty.

The dynamic program uses `WithBot NNReal`, with bottom meaning infeasibility. Its source proves both feasibility directions, attainment, and comparison against every admissible competitor. The anchored result assumes explicit input validity, injective taxon selection, coverage, anchor exclusion and sufficient recursion fuel. Those are the manuscript's tree/input conventions, not hidden optimum or locality assumptions. The reference implementation uses exact `Fraction` arithmetic and visits each unordered split once; the local-score symmetry is proved in source.

The quartet module defines semantic deletion before relating it to the finite incidence table. It proves the image criterion, constructive inverse, block shifts, rank 11 using an explicit four-dimensional kernel equivalence, and every numerical assertion of the counterexample. The canonical table is ordered by middle/missing taxon and lexicographic pairing throughout the paper, Python and Lean source.

## Executed computations

All commands below were run successfully from the question directory after the final algorithm changes:

```sh
python3 checks/verify.py
python3 checks/matrix.py
```

Results of the independent graph calculation:

```json
{
  "binary_trees": 1065,
  "center_identity_checks": 307350,
  "exact_dp_comparisons": 18,
  "anchor_invariance": true,
  "infeasible_zero_distinguished": true,
  "iterative_reconstruction_taxa": 1100
}
```

The graph oracle generates unrooted binary trees by edge insertion, physically deletes unused leaves and suppresses degree-two vertices. It is independent of the algorithm's center scoring. The 18 comparisons use conflicting rational weights and both unrestricted and guide-union families. The 1,100-taxon check exercises iterative output reconstruction; it is not a performance benchmark of full optimization at that size.

The separate matrix calculation passed: 225 semantic restrictions checked with an independent graph-distance oracle; exact symmetry and square identity; rational Gaussian-elimination rank 11; 15 inverse and shifted-weight examples; and the full zero-agreement example. Direct intact optimum is 1. Expanded scores are `[12,4,4,10,5,5,10,5,5,5,5,10,5,5,10]`, with unique maximizer 0 and intact score 0.

The six-taxon example was run and returned `23/2`. The saved output is reproducible from `examples/input.json`.

## Source and submission checks

`python3 lean/scripts/check_package.py` checks identical shared definition blocks in the standalone Challenge, exact Challenge/Solution target statements, target-list/Comparator/metadata agreement, and absence of unintended proof admissions or extra axioms in implementation sources. The Challenge imports only Mathlib; it has the intended 17 submission holes. The Solution imports the implementation and discharges the same signatures. Both shared definition blocks live in one canonical module so Lean generates
the same auxiliary constants in the library and Challenge.

Lean is pinned to `v4.37.0-rc1`, with Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` in the manifest. API review used that Mathlib source and Lean core source. The pinned Lake build checked the finite certificate in a 12 GiB memory cgroup with one Lean thread. The enforcing audit checked 443 library declarations. That audit and all 17 independent target checks found only the permitted `propext`, `Quot.sound`, and `Classical.choice` axioms. The sandboxed Comparator accepted the separately exported Challenge and Solution using the default Lean kernel, with NanoDa disabled in a temporary configuration.

The v0.4 metadata records all 17 verified targets. The submission project path is `svdquintets.4-exact-amalgamation/lean`. Its structure follows the requested `fischer2025-perfect.3-fixing-taxon-extremum` reference.

## Manuscript and corrections

The updated PDF was rebuilt with Tectonic and checked for out-of-page text and unresolved references. The bibliography uses A. Richards and dates the Vachaspati slides to 8 March 2016.

Independent review found and corrected: undeclared implicit Lean type variables under `autoImplicit = false`; source simplification/API details; the unrestricted complexity bound's missing `+1` when the input is empty; explicit preprocessing qualifications; and recursive reconstruction that failed on a 1,100-taxon caterpillar. The final matrix source includes the nonnegative-shift assertion so that Theorem 3 has no omitted formal conclusion.

## Limits of the result

The paper's deterministic claims are complete as stated. Python execution/parser correctness and operation counts are not formalized. Arithmetic-operation bounds do not include the bit complexity of growing rationals. A restricted family can exclude the unconstrained optimum. The fixed-five-taxon score-image criterion is not claimed to characterize all interacting collections on larger taxon sets. No sequence-level statistical consistency, first-ever quintet assembly, polynomial unrestricted algorithm or optimization-hardness result is claimed.

The prior-work record explicitly credits existing assembly and generic dynamic programming and records the full-text check of Richards’s original question. Remaining statistical and scaling work is separated from the proven objective and exact characterization.
