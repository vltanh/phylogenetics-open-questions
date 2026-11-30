# Verification record

## Status

**Source-reviewed, uncompiled Lean proof draft.** No Lean executable, compiler, kernel axiom audit, Comparator or NanoDa run was invoked. The independent Python checks and source/interface checks described below are completed or reproducible checks of their stated scope; they are not kernel verification.

The mathematical development is pinned to Lean/Mathlib `v4.37.0-rc1`. The Mathlib source used for API review was the corresponding local checkout. Review checked the actual signatures of `integral_comp_eval`, `iIndepFun_pi`, `hasSubgaussianMGF_of_mem_Icc`, `HasSubgaussianMGF.sum_of_iIndepFun`, `HasSubgaussianMGF.measure_ge_le`, finite real-measure union bounds, supremum bounds, and the ordered multiplication/square lemmas used by the confidence calculation.

## Mathematical checks

The deterministic argument was independently reviewed: every false signature has one of three explicit contradictions, each yields the stated residual lower bound, a distinguishing quintet transfers it to the global maximum, and $4e<\tau\le g$ gives strict separation. All constants in the default $5e$ choice and the generalized $ce$, $c>4$, sample bound were reviewed.

The probability argument uses `Measure.pi` for the full observations, derives the product-coordinate integral and independence, obtains the sum's subgaussian parameter, bounds both tails, and takes a finite union. It does not assume a concentration inequality or the desired failure bound as a hypothesis. The consistency theorem bounds the actual product-measure failure probabilities by a vanishing confidence schedule. The explicit polynomial schedule also has source proofs of its range, vanishing value, vanishing radius and resulting actual failure probability.

The formal object `Root` is the fixed table of 105 signatures. Its interpretation as the labeled rooted trees is checked by the generator and primary-source comparison, rather than by a separately formalized graph datatype. Likewise, the graph witness criterion and the MSC sampling-consistency bridge are applications outside the numbered Lean claim set. The Python CLI uses floating-point arithmetic and has no program-refinement theorem.

## Independent exact computations

1. **Finite tables:** `python3 checks/build_tables.py --check` regenerates all label permutations of the three canonical rooted shapes, checks their automorphisms, retains exactly 105 signatures (60 caterpillar, 30 balanced, 15 pseudo-caterpillar), and validates all 10,920 explicit contradiction witnesses. It also compares the generated JSON and Lean table files byte-for-byte.
2. **Graph, score and Newick checks:** `python3 checks/verify_root_margin.py` covers every labeled unrooted binary tree on five through seven taxa: 15, 105 and 945 trees, respectively. It verifies coverage and injective root restrictions, checks all 6,750 possible quintet families on five and six taxa against the vertex criterion, and compares 224,070 rooted restrictions with independent split-based unrooted extractions. Exact rational perturbations produce 10,920 false-score lower-bound checks. Newick tests cover accepted equivalent encodings, eight invalid inputs, both confidence calibrations, and a round-trip check of the emitted rooted Newick topology.
3. **Independent MSC generation:** `python3 checks/verify_msc.py` generates 81 positive-length laws from labeled Kingman merger histories, with the three internal survival factors independently in ${1/4,1/2,3/4}$, across all three canonical rooted shapes. Every law includes all 105 rooted gene topologies before root suppression. It checks invariant identities, all direct strict orders, normalization, positivity, and 8,424 wrong-score bounds under rational zero-sum perturbations. It does not use the published ADR polynomials to generate these laws.

The saved records are `checks/root_margin_results.json` and `checks/msc_results.json`. These computations use no stochastic simulation. Rational score checks retain `Fraction` arithmetic for all nonzero terms; the zero sentinel does not approximate a probability or alter any positive maximum.

## Source and submission checks

The source checker `python3 lean/scripts/sync_interfaces.py --check` compares independent Challenge/Solution definitions and theorem headers against the substantive source. Definitions are copied from `TableData.lean` and `Defs.lean`; the Challenge imports Mathlib only, and the Solution imports the proof project. Deliberate proof holes are confined to Challenge theorem bodies. The proof development contains no `sorry`, `admit`, custom axiom or `native_decide`.

The finite `decide` certificate has increased recursion and heartbeat limits for a future Lean run. This adjustment does not establish that elaboration succeeds. The permitted standard axioms are `propext`, `Quot.sound` and `Classical.choice`; a future executable axiom audit is supplied in `lean/scripts/Audit.lean`.

The Palomar metadata uses the official `formalization.yaml` v0.4 schema. The review archive includes pinned project files, independent interfaces, paper source/PDF, implementation, exact checks and a SHA-256 manifest. Run `python3 checks/package.py --check` for source and archive integrity checks. Archive preparation is not a claim of registry submission or formal acceptance.

## PDF review

The final eight-page PDF was generated from `docs/paper.tex`, rendered at 100 dpi, and every page was visually reviewed for formulas, tables, citations and clipping. The final build has no overfull boxes or unresolved citations/references. A last layout revision changed only pages 2 and 7; those pages were inspected again and the other six final page images matched their already-reviewed images byte-for-byte. `checks/pdf_review.json` records the PDF hash and review status. Build intermediates and page renders are temporary; the deliverable PDF is retained in `docs/`.
