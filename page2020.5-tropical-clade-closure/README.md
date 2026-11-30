# Clades and complete topologies in tropical tree polytopes

**Question:** `page2020.5`, Page–Yoshida–Zhang (2020), Section 7: understand the map from tropical tree space to tree topologies so that tropical PCA can be interpreted.

**Status: Partial.** This package contains claimed complete characterizations of individual clades, joint clade feasibility and best common margins, and exact queries for prescribed complete topologies, including unresolved ones. It also proves a reverse reduction from general finite-coordinate max-plus feasibility using positive fully binary input trees. The broader interpretation and structure of the entire topology map remain open.

The [paper](docs/paper.pdf), [TeX source](docs/paper.tex), [Lean draft](lean/CladeClosure.lean), and [Palomar package](lean/palomar/CladeClosure/) use the same explicit ultrametric coordinates and clade inequalities. The proofs are **source-reviewed and uncompiled**. **Lean compilation, kernel verification, an executable axiom audit, Comparator/NanoDa, and Palomar submission have not been run.** No independent human proof or novelty review is claimed.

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

5. **Complete joint decision and margin characterization.** For each candidate clade and crossing pair, form a max-plus row with `A_rj = h_j(C)` and `B_rj = u_j(x,y)`. Every desired margin is at least `δ` exactly when `Aλ + δ ≤ Bλ`. Choosing one right-hand term per row gives a directed policy graph. The exact common-margin optimum is

   ```text
   max_policy min_simple_cycle (-total_edge_weight / cycle_length).
   ```

   The optimum is attained, even when nonpositive. Joint realization is equivalent to strict positivity. Simple-path maxima produce coefficients; critical cycles certify upper bounds. The complete policy certificate can be exponential.

6. **Exact full-topology queries.** Coordinates belonging to the same target least-common-ancestor node must agree, and child-node coordinates must be strictly below their parent. The resulting mixed weak/strict max-plus system decides exact binary or unresolved topologies. Equality constraints prevent a requested multifurcation from being silently replaced by a binary refinement. This standard topology-cell description and the general graph/policy methods are credited background.

7. **A reverse complexity result under phylogenetic restrictions.** An arbitrary max-plus row `A_rλ < B_rλ` is exactly the separation of one cherry in a three-taxon block. All blocks attach to a common binary skeleton. Explicit finite-entry padding and the integer perturbation `ε = 1/(m+q+1)` show polynomial-time equivalence with general max-plus feasibility over finite real coefficient vectors, even when every input is positive and fully binary. Through the established finite-vector game correspondence, joint clade feasibility and prescribed binary-topology feasibility are mean-payoff-equivalent. This is a reverse encoding, not a claim of a new general game solver or NP-hardness.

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
| [Akian–Gaubert–Guterman (2012)](https://doi.org/10.1142/S0218196711006674) and [Möhring–Skutella–Stork (2004)](https://doi.org/10.1137/S009753970037727X) | Classical max-plus/game equivalence. Finite-vector feasibility corresponds to all initial states winning; the paper explicitly separates this from nontrivial vectors with `−∞` coordinates. |

The proposed contribution is the arbitrary-sample clade criterion and sharp coverage threshold, the exact joint-margin interpretation, and the reverse reduction into fully binary tree-topology queries. Cycle tests, policy enumeration, max-plus feasibility algorithms, and topology-cell coordinates are not claimed as new. The primary-source audit did not locate the disjoint-block reverse encoding or these precise clade results. This is a bounded novelty check; independent human priority review remains pending.

## Exact implementation

The reference implementation uses Python's standard-library `Fraction`; decimal floats should be supplied as strings if their exact decimal values are intended. Taxa use zero-based indices. Diagonals are ignored and output as zero.

```sh
python3 checks/clades.py checks/example.json
python3 checks/clades.py checks/example.json --enumerate
python3 checks/verify.py
python3 checks/joint.py checks/joint-example.json --output checks/joint-example-result.json
python3 checks/verify_joint.py
python3 checks/source_audit.py
```

`clade_query` returns the answer, exact optimal margin, tropical coefficients, canonical witness, closure, and (if impossible) an outsider with per-input inequalities. Singletons, the full set, and the empty set are handled explicitly; they have no finite separation margin in the sense used for proper nontrivial clades.

`closed_sets` implements Ganter's NextClosure. It includes trivial subsets so the documented polynomial-delay claim applies directly to successive closure outputs.

For `joint.py`, supply `trees` and a list of `clades`. Set `exact_topology: true` to request exactly that hierarchy; otherwise additional clades are allowed. The output includes the exact optimal common margin, coefficients and a tree witness when available, and a critical-cycle bound for each policy. The sample has two individually available but incompatible-in-the-hull cherries and returns optimum zero. The solver's default policy limit is 250,000; exceeding it produces **no feasibility conclusion**. This exhaustive exact reference engine is for small instances. Its exported matrices can be passed to existing max-plus/game solvers for larger inputs.

The matrix API also accepts `A`, `B`, and one Boolean `strict` flag per row. `encode_matrices` implements the disjoint-triple reduction, and `sparse_padding` removes missing coefficients using the proved explicit bound. Sparse rows with no left term are tautologies; a remaining row with no right term is infeasible.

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

The extension's independent exact checks in `checks/joint-results.json` passed:

| Joint/reduction check | Count |
|---|---:|
| Exact reverse margin identities | 720 |
| Positive fully binary input checks | 180 |
| Integer strictness equivalences | 90 |
| Sparse finite-entry padding equivalences | 72 |
| Joint optima versus complete segment minimax search | 136 |
| Exact binary and unresolved topology decisions | 144 |
| Independently verified policy/cycle certificates | 532 |
| Rejected forged unbounded certificate | 1 |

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
| Constructive finite cycle criterion and bounded potentials | `cycle_criterion`, `path_potential_bounds`, `integer_relaxation` | `Paths.lean` |
| Exact policy and joint optimum | `exact_matrix_optimum`, `exact_joint_optimum`, `joint_realizability` | `Policies.lean`, `Joint.lean` |
| Complete topology coordinate comparisons | `mixed_cycle_characterization`, `coordinate_conditions_bridge` | `Mixed.lean` |
| Integer strict/weak bridges | `weak_integer_iff_strict`, `strict_integer_iff_margin` | `Strictness.lean` |
| Sparse finite-entry reduction | `sparse_bounded_witness`, `padded_forces_span`, `finite_padding_equivalence` | `Padding.lean` |
| Actual ultrametric blocks and exact margin | `block_ultrametric`, `encoded_margin`, `encoded_topology_iff` | `Encoding.lean` |
| Positive fully binary reverse reduction | `integer_binary_encoding` | `Encoding.lean` |

The formalization proves the hull, clade, cycle-sufficiency, bounded-potential, and reduction bridges themselves. It does not assume a clade, feasibility, or graph-potential oracle. It works with actual ultrametric coordinates and proves positivity and absence of equilateral three-taxon restrictions for the fully binary encoding. The classical equivalence with rooted graphs, the hierarchy-to-coordinate-cell description, the established game correspondence, NextClosure correctness, Python execution, and bit/runtime accounting are credited background or outside Lean.

## Palomar preparation

Forty-nine independent Challenge targets use definitions copied exactly from `Defs.lean` and `JointDefs.lean`. The Challenge imports only Mathlib. The Solution imports the proof library and restates each target signature word for word. The comparator permits only the standard axioms `propext`, `Quot.sound`, and `Classical.choice`.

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

The joint decision and common-margin subproblems are now characterized. Remaining mathematical work includes compact structural descriptions and enumeration of whole topology maps, practical specialized solvers, and biological interpretation of their cells. The overall catalogue question remains **Partial**. Remaining verification work is Lean elaboration/kernel checks, executable axiom review, Comparator/NanoDa, and independent human proof and novelty review.

## Submission bundle

[palomar-submission.zip](palomar-submission.zip) contains this question's paper, Lean project, metadata, and checks. [SUBMISSION.md](SUBMISSION.md) specifies the project path, review status, and verification commands. [MANIFEST.sha256](MANIFEST.sha256) covers the source files; [palomar-submission.zip.sha256](palomar-submission.zip.sha256) covers the archive.
