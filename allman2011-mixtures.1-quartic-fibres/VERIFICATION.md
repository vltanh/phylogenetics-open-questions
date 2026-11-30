# Verification record

**29 November 2026 — source-reviewed, uncompiled research draft.**

## Mathematical review

The concrete model, the 12-observable table, both directions of the inverse, all denominator conditions, the threshold counting argument and the six-witness exhaustion were reviewed in source. A second agent independently checked the inverse and exact algebraic values; a further cross-review checked the original biological domain and the four-roots/six-pairs exhaustion. These are automated mathematical reviews, not human peer review or kernel verification.

The denominator conditions explicitly include both mixing weights, the two left ratios, their difference, both left factors, the difference of left products, and the six dual-row entries. No zero denominator is silently divided away. Repeated roots are deduplicated before counting. Class swaps count separately throughout.

## Checks actually run

| Check | Result |
| --- | --- |
| Exact quartic coefficient identity and factorization | Passed with rational arithmetic |
| Four distinct real roots and quadratic-field certificates | Passed |
| All six unordered algebraic candidate tuples | Same exact observables and prescribed ratio pairs |
| Biological filter | Exactly pairs 1, 3 and 4; their swaps give six |
| Strict parameter enclosure for accepted rows | 33 exact rational interval checks |
| Literal hidden-state JC pattern probabilities | 1,536 exact equalities |
| Independently computed Walsh/Fourier transform | 1,536 exact comparisons |
| Exact SymPy enumerator, new example | Six ordered preimages |
| Exact SymPy enumerator, published example | Eight ordered preimages, credited to Allman et al. |
| Canonical Challenge/Solution/proof-header comparison | 23 identical statement headers |
| Proof-module/Solution admission and new-axiom scan | None found |
| Challenge dependency check | Only canonical definition modules imported |
| Paper build and visual inspection | Six pages rendered; every page inspected |

The independent `checks/verify.py` uses only `fractions.Fraction` and exact arithmetic in `Q(sqrt(208677757430449))`. It neither imports SymPy nor calls the enumerator. The explicit expressions it verifies are also included as readable rational coefficient pairs in `checks/witness-exact.json`. Consequently its arithmetic is independent of the symbolic inversion code. It checks all 256 observable patterns under the literal JC hidden-state law for each unordered candidate, including the rejected algebraic candidates.

The exact output records are `checks/verification-results.json`, `checks/six-result.json`, `checks/eight-result.json`, and `checks/source-audit.json`. The source checker is reproducible from the final files.

## Lean boundary

No Lean compiler, elaborator or kernel was run. Comparator and NanoDa were not run. The `#print axioms` audit is supplied but was not executed. Therefore the actual transitive axiom sets have not been certified. The comparator permits only `propext`, `Quot.sound`, and `Classical.choice`; this is a checking policy, not an observed audit result.

The proof sources contain full tactic proofs of the actual phylogenetic claims. They contain no `sorry`, `admit`, new `axiom`, `unsafe` implementation or `native_decide`. The 23 intentional Challenge holes are separate from the proof development. Static scanning and source-level review cannot establish that all tactic scripts elaborate; elaboration details may still require correction when compilation is later performed.

Named finite-set and polynomial APIs were inspected in Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, matching the pinned manifest. In particular the degree, root-count, filtered-cardinality and injection-cardinality lemmas used in `Bounds.lean` have matching source signatures.

## Paper/formal statement map

| Paper | Main Lean declarations |
| --- | --- |
| Lemma 1, complete Fourier table | `fourier_table`, `observable_complete` |
| Minor and covariance factorizations | `delta_factor`, `covariance_factor`, `nonzero_delta_excludes_zero_weight` |
| Theorem 2, complete inverse | `nonzero_candidate`, `decode_inverse`, `decode_forward`, `decode_encode`, `decode_nonzero`, `regular_fibre_enumeration` |
| Theorem 3, regular eight bound | `quartic_degree`, `regular_finite_fibre_bound`, `regular_fibre_list_bound` |
| Theorem 4, exact six witness | `sample_regular`, `sample_quartic`, `sample_roots`, `candidate_observations`, `candidate_biological_iff`, `six_distinct`, `six_preimages_exact`, `six_full_fourier_preimages`, `witness_interior` |

The formal model is the concrete JC Fourier parametrization. Equality with raw pattern distributions uses the standard invertibility of the Fourier transform, as stated in the paper; this transform theorem is not separately reproved in Lean. The independent literal-law/Walsh checks support the exact witness interpretation. The original generic-degree computation is background only and is not an axiom or premise of the inverse or bound.
