# Verification receipt

Status recorded 29 November 2026. No Lean compilation was performed.

## Executable mathematical checks

Command from this directory:

```sh
python checks/verify.py
```

The test generator enumerates all labelled binary trees on four through seven taxa, chooses quartet representatives independently on internal paths, adds duplicate/displayed records, and samples larger trees. An independent literal adjacency-tree model checks quartet display, every intermediate quotient's path coverage, zero-good/cherry equivalence, and complete quartet-resolution agreement for the small trees. Both queue orders are exercised. It also checks the three-leaf base, malformed records, no-zero failure, failed final validation, and the sparse definitive boundary example.

Observed result (independently reproduced by the coordinating agent):

```json
{
  "systems": 3212,
  "decodings": 6424,
  "quotient_invariant_steps": 12384,
  "exhaustive_resolution_checks": 625104,
  "max_taxa": 100,
  "sparse_definitive_counterexample": true,
  "fallback_and_input_validation": true
}
```

An additional `python checks/deep_output.py` regression passed on a 2,000-taxon caterpillar. Graph construction and Newick serialization use iterative traversals, avoiding dependence on Python recursion depth.

Finite checks support the implementation; they are not a replacement for the unbounded mathematical proof.

## Lean source review

The proof library uses complete binary compatible edge-side families, actual quartet separation, literal three-block vertex partitions and inverse-image quotient sides. It does not assume the desired zero-good or preservation conclusions. The observed reduction relation has no hidden target tree.

- The authoring agent reviewed every module and checked selected Mathlib declarations at the pinned commit.
- A second agent reviewed the definitions, zero-good model, quotient proof and geometry correspondence.
- A third agent audited `Cherries.lean` and `Recovery.lean`, including side reconstruction, the three-leaf base and strong induction. It repaired finite-union simplification and induction-case syntax issues.
- Another independent agent audited `Bounds.lean`, including the direct quadratic corollary, disjoint cherries, doubling and log-charge sum. No remaining mathematical or source mismatch was identified.
- Static checks compare the independent Challenge's definitions and target headers, check `module` headers, detect proof admissions/custom axioms outside Challenge, and validate target names/import separation.

The standard graph/split representation is background shared by the paper and formal definitions. Python's execution is not given a formal operational semantics: Lean proves the exact decoder relation and the numerical charging inequalities; the implementation correspondence and word-RAM argument are in the paper.

## Pending checks

Lean elaboration, compilation, kernel replay, the prepared `#print axioms` script, Palomar Comparator and NanoDa were not run. Therefore the source has **not** been kernel-verified. The metadata labels the targets `proof-draft-uncompiled`. Intentional `sorry` statements occur only in the independent Challenge, where they define the submission tasks; proof-library and Solution admissions are zero.

The Comparator allowlist is the standard `propext`, `Quot.sound`, `Classical.choice`; it is a prospective audit policy, not a measured dependency report. No custom axioms are declared. No human expert review, Palomar submission or acceptance is claimed.

## Weighted continuation checks

`python checks/verify_robust.py` passes with:

```json
{
  "noisy_systems": 1073,
  "exact_recoveries": 2146,
  "local_pollution_cases_beyond_total_bound": 145,
  "local_pollution_exact_recoveries": 290,
  "heap_vs_full_recomputation": 216,
  "max_taxa": 64,
  "sharp_equality_counterexample": true,
  "rational_input_validation": true
}
```

The global cases enumerate all labelled binary trees through seven taxa and sample larger trees. The local cases deliberately exceed the total-noise corollary; their pollution is checked directly from each literal vertex's three leaf-branch colors, not inferred from the decoder. Both deterministic tie orders recover the original tree. Differential tests compare every selected pair and score with independent full recomputation, including inputs outside the theorem's assumptions. The equality example demonstrates a wrong minimum-support choice. All weights and comparisons are exact rational numbers.

The author independently reviewed the indexed heap, pair updates/removals, incidence movements, original-cluster-size accounting, rational parser, and honest disagreement reporting. The coordinating agent independently reviewed `WeightedGeometry.lean` and `WeightedRecovery.lean`, including actual vertex memberships, all eight separation orientations, quotient witness survival and pollution pullback, finite minimum selection, induction and deletion/insertion arithmetic. The four-taxon boundary adds finite decidable source proofs; these have not been executed by Lean.

The independent Challenge now has **40 targets**, **459 lines**, and **20,710 bytes**. Source checks find identical shared definitions and exact target headers, `module` first in every Lean file, no proof-library/Solution admissions or custom axioms, and only Mathlib imports in Challenge. The original uncompiled status remains unchanged; there is no new compiler, kernel, Comparator or NanoDa receipt.
