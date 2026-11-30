# Exact clade queries in tropical tree polytopes

**Question:** `page2020.5`, Page–Yoshida–Zhang (2020), Section 7: understand the map from tropical tree space to tree topologies so that tropical PCA can be interpreted.

**Result:** a complete characterization and exact algorithm for **individual clade realizability**, for any number of taxa and any finite nonempty sample of ultrametric trees. The broad question about complete topologies remains **partial**.

The [paper](docs/paper.pdf), [TeX source](docs/paper.tex), [Lean draft](lean/CladeClosure/Closure.lean), and [Palomar package](lean/palomar/CladeClosure/) use the same explicit ultrametric coordinates and clade inequalities. The proofs were source-reviewed by research agents. **Lean compilation, kernel verification, an executable axiom audit, Comparator/NanoDa, and Palomar submission have not been run.** No independent human proof or novelty review is claimed.

## Main results

Let `P = tconv(u¹,…,uᵐ)` on `n` taxa. For a candidate clade `C` with at least two taxa, let `hⱼ(C)` be the largest distance between two distinct members of `C` in input `j`.

1. **Exact maximum separation.** The coefficients `λⱼ = −hⱼ(C)` give

   `zᶜ_ab = maxⱼ(uʲ_ab − hⱼ(C))`.

   Its internal height is zero. For every other hull point `w`, each normalized coordinate satisfies `w_ab − h_w(C) ≤ zᶜ_ab`. Thus `zᶜ` attains the largest possible clade separation margin, including the exact nonpositive optimum when realization fails.

2. **Complete closure criterion.** `C` occurs as a clade somewhere in `P` exactly when

   `C = ⋂ⱼ smallest_input_cladeⱼ(C)`.

   Equivalently, `C` is an intersection of one clade from each input, allowing the full taxon set. This depends only on input topologies. The intersection map is a closure operator. The code returns a canonical realizing tree or an outsider contained in every input closure, which certifies impossibility.

3. **Sharp universal characterization.** Every taxon subset can be realized individually exactly when every coatom `X \ {x}` is already a clade of some input. For `n ≥ 3`, this requires at least `n` inputs, and `n` suffice. The result holds for any positive fully binary input trees whose root splits isolate the respective taxa; their remaining resolutions and branch lengths are arbitrary.

4. **Exact limit of the criterion.** Compatible clades need not be jointly realizable. For any two disjoint nontrivial subsets `C,D`, take the two trees with within-`C` or within-`D` distance `1` and all other distances `2`. Each designated clade is individually available, but a common realizing tropical combination would require both `λ₁ > λ₂` and `λ₂ > λ₁`.

The query algorithm uses `O(m n²)` arithmetic operations. A finite scan-count theorem is included in Lean. Applying the **classical** NextClosure algorithm to the proved closure operator gives polynomial-delay enumeration of all closed subsets, including trivial ones. The enumeration theorem is credited to Ganter, not claimed as new.

## Selection and literature audit

This question was selected after excluding earlier tropical packages on unique medians, Fermat–Weber vertices, Stiefel containment, symmetric consensus, and the PCA median conjecture. It has a direct computational target and a uniform characterization, rather than a fixed-taxon case analysis.

| Primary source | Existing result and relation to this package |
|---|---|
| [Page–Yoshida–Zhang (2020)](https://doi.org/10.1093/bioinformatics/btaa564) | Cell decompositions compatible with tree topology; Section 7 poses the broader topology-map direction. |
| [Lin–Monod–Yoshida (2022)](https://doi.org/10.1007/s00454-022-00410-y) | Single-tree pair closure, Definition 4.5; necessary conditions for complete segment topologies, Theorem 4.15. Remark 4.17 and Example 4.19 explain that those conditions are not sufficient. |
| [Cox (2023)](https://doi.org/10.2140/astat.2023.14.71) | Generic segment topology changes and rearrangement counts. |
| [Develin–Sturmfels (2004)](https://doi.org/10.4171/dm/154) | Tropical convexity and its basic geometric constructions. The normalized maximum is a specialization of max-plus residuation. |
| [Ganter (1984; reprint 2010)](https://doi.org/10.1007/978-3-642-11928-6_22) | Classical NextClosure enumeration, applied through the new clade closure oracle. |

The proposed contribution is the arbitrary-sample individual-clade criterion, its exact separation optimum and certificates, and the universal coatom characterization with sharp generator threshold. The literature audit did not find these statements in the sources above. That is a bounded novelty check, not a guarantee that no equivalent result exists elsewhere.

## Exact implementation

The reference implementation uses Python's standard-library `Fraction`; decimal floats should be supplied as strings if their exact decimal values are intended. Taxa use zero-based indices. Diagonals are ignored and output as zero.

```sh
python3 checks/clades.py checks/example.json
python3 checks/clades.py checks/example.json --enumerate
python3 checks/verify.py
```

`clade_query` returns the answer, exact optimal margin, tropical coefficients, canonical witness, closure, and (if impossible) an outsider with per-input inequalities. Singletons, the full set, and the empty set are handled explicitly; they have no finite separation margin in the sense used for proper nontrivial clades.

`closed_sets` implements Ganter's NextClosure. It includes trivial subsets so the documented polynomial-delay claim applies directly to successive closure outputs.

## Verification evidence

The exact checks recorded in [results.json](checks/results.json) passed:

| Check | Count |
|---|---:|
| Exhaustive four-taxon input pairs, including a star | 256 |
| Complete coordinate-order event points on those segments | 2,496 |
| Independent exact global-margin comparisons | 2,560 |
| Three-input systems compared to direct intersections of input clades | 48 |
| Closure monotonicity checks | 12,960 |
| Exact rational normalized-domination checks | 4,512 |
| Explicit universal formula instances | 1,016 |
| Positive fully binary coatom-refinement instances | 1,016 |
| Simultaneous-clade obstruction event points | 7 |

The two-input checker includes every coordinate-order breakpoint and interval, so its margin comparison is not a random coefficient test. Other finite checks support the general proofs and do not replace them.

## Paper-to-Lean map

All names below are in namespace `CladeClosure`.

| Paper | Formal declarations | File |
|---|---|---|
| Tropical hull stays ultrametric | `tropical_ultrametric` | `Maxima.lean` |
| Theorem 1 | `canonical_is_greatest_normalized`, `normalized_le_canonical`, `separation_maximum`, `realizable_iff_canonical` | `Maxima.lean` |
| Clade iff positive gap | `clade_iff_positive_separation` | `Maxima.lean` |
| Lemma 2 | `treeClosure_is_clade`, `treeClosure_minimal`, `mem_treeClosure_iff_anchor` | `Closure.lean` |
| Theorem 3 | `realizable_iff_hullClosure`, `clade_hull_characterization`, `realizability_topology_invariant`, `clade_in_hull_iff` | `Closure.lean` |
| Corollary 4 | `hullClosure_extensive`, `hullClosure_mono`, `hullClosure_idempotent` | `Closure.lean` |
| Theorem 5 | `universal_iff_coatoms`, `universal_card_lower`, `universal_formula`, `universal_family` | `Sharp.lean` |
| Proposition 6 | `disjoint_clade_obstruction` | `Sharp.lean` |
| Proposition 7, finite scan count | `canonical_scan_bound` | `Costs.lean` |

The formalization proves the smallest-clade and hull bridges themselves. It does not assume clade realizability, a tree-topology oracle, or the desired closure theorem. It works with explicit ultrametric coordinates; the classical equivalence to rooted equidistant graphs is cited background. Standard NextClosure correctness, execution of the Python program, and machine-level bit/runtime accounting are outside the Lean proof.

## Palomar preparation

Twenty independent Challenge targets use definitions copied exactly from `Defs.lean`. The Challenge imports only Mathlib. The Solution imports the proof library and restates each target signature word for word. The comparator permits only the standard axioms `propext`, `Quot.sound`, and `Classical.choice`.

```sh
python3 lean/scripts/sync_challenge.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CladeClosure/comparator.json
```

Only the first command is a static check and was run for this draft. The remaining commands are the next verification gates, not recorded successes. Lean and Mathlib are pinned to `v4.37.0-rc1`; the Mathlib commit is pinned in `lake-manifest.json`. Submit with this directory's `lean/` as the project root after those gates succeed. Nothing has been submitted.

## Layout and remaining work

The reference layout is preserved: `docs/paper.tex` and PDF; `lean/CladeClosure/` proof sources; `lean/palomar/CladeClosure/` independent submission files and v0.4 metadata; `lean/scripts/` static synchronization and later axiom audit; and `checks/` the exact reference algorithm and independent checks.

Remaining mathematical work is **joint** clade/topology realization and simultaneous margin optimization. Proposition 6 rules out treating the individually available clades as a freely combinable hierarchy. Remaining verification work is Lean elaboration/kernel checks, strict axiom review, Comparator/NanoDa, and independent human proof and novelty review. These limitations are part of the draft's stated scope.

## Submission bundle

[palomar-submission.zip](palomar-submission.zip) contains this question's paper, Lean project, metadata, and checks. [SUBMISSION.md](SUBMISSION.md) specifies the project path, review status, and verification commands. [MANIFEST.sha256](MANIFEST.sha256) covers the source files; [palomar-submission.zip.sha256](palomar-submission.zip.sha256) covers the archive.
