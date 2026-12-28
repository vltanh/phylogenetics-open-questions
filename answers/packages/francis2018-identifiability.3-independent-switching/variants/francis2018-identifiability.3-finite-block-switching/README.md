# Finite-block support and switching-coordinate recovery

**Question:** `francis2018-identifiability.3` (Francis–Moulton, 2018).

**Result:** an explicit finite-block support test extends the small-switching
identifiability argument to unknown, unequal reticulation-specific switch
probabilities and competing networks with different reticulation counts bounded
by `R`. Zero switching probabilities are allowed, with the source model's uniform
initial parent assignment retained.

**Additional result:** for every independent binary-switching matrix with rates
`0 < p_i < 1`, `p_i ≠ 1/2`, we characterize all hidden-state relabellings preserving
the matrix. They are exactly coordinate permutations with matching rates,
followed by bit translations. This identifies the rate multiset and cube
coordinates from an arbitrarily permuted transition matrix. Repeated rates and
rates above one half are allowed. An exact reconstruction algorithm and a
counterexample at endpoint rates accompany the proof draft.

**Half-rate extension:** the rate multiset is identifiable from the transition
matrix for **every interior rate vector**, including rates equal to `1/2`.
Equal matrix rows form classes of size `2^h`, where `h` is the number of half-rate
coordinates. Summing over target classes gives the non-half switching matrix.
Its rates are recovered as above, and `h` copies of `1/2` are added. Fair-bit
labels inside each class remain arbitrary. This extension assumes the transition
matrix is supplied; it does not claim hidden-observation identification at
singular half-rate transitions.

For a finite library of `M ≥ 2` distinct emission laws, the test uses `L = M − 1 ≥ 1`
sites. A singleton library has known support and needs no observation. A product score for target `t` is exactly dual to constant-emission
experiments. If `B_t` bounds that score and `q` is the probability of changing the
initial emission label, its expectation differs from the initial weight by at
most `(B_t + 1) q`. In the actual independent-switching RM experiment,
`q ≤ (L − 1) Σ_v p_v`. Therefore

```text
(B_t + 1) (L − 1) Σ_v p_v < 2^(−R−1)
```

guarantees that the score exceeds `2^(−R−1)` exactly when target `t` occurs.
The condition is uniform over the model class; competing switch vectors and
reticulation counts can differ. A deterministic error certificate also covers
inaccurate estimates of the block distribution.

## Deliverables

- [Manuscript source](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Canonical finite-law definitions](lean/IndependentSwitching/Defs.lean).
- [Lean proof draft](lean/IndependentSwitching/Main.lean), including the
  cumulative-XOR state trace, actual normalized Bernoulli mask law, and uniform
  initialization.
- [Switching-kernel definitions](lean/IndependentSwitching/RateDefs.lean) and
  [coordinate and rate proof draft](lean/IndependentSwitching/RateRecovery.lean).
- [Half-rate definitions](lean/IndependentSwitching/HalfDefs.lean),
  [row-quotient proofs](lean/IndependentSwitching/HalfRates.lean), and
  [all-interior conjugacy proof](lean/IndependentSwitching/HalfConjugacy.lean).
- [Exact reference estimator](checks/recover.py), [checks](checks/verify.py), and
  an [actual three-taxon RM example](checks/example.json).
- [Exact matrix reconstruction](checks/rates.py), [matrix checks](checks/verify_rates.py),
  and [permuted-matrix example](checks/rate_example.json).
- [Palomar Challenge](lean/palomar/IndependentSwitching/Challenge.lean),
  [Solution](lean/palomar/IndependentSwitching/Solution.lean),
  [configuration](lean/palomar/IndependentSwitching/comparator.json), and
  [metadata](lean/palomar/IndependentSwitching/formalization.yaml).
- [Verification and source record](checks/VERIFICATION.md).

## Scope

The new Lean statements concern actual finite outcome laws with nonnegative,
normalized probability tables. The principal RM theorem uses independent
Bernoulli switches indexed by `(site boundary, reticulation)` and the cumulative
XOR of their masks. It recovers the image of a parent-assignment-to-emission map;
that map need not be injective.

For the original tree-child graph class, known mutation tables separate the
unsuppressed embedded spanning trees, and the published graph reconstruction
theorem identifies the network from their set. Graph construction, those
published graph results, and tree-table identifiability are credited inputs, not
mechanized here. The exact checks independently construct one source-model
network's emissions by summing hidden vertex states.

**Remaining open here:** observation-law identification at half-rate singularities,
general endpoint regimes, joint recovery with unknown mutation parameters,
root-adjacent reticulations,
general network reconstruction from a recovered emission set, and practical
polynomial-time library enumeration. The catalogue question remains **partial**.

The result is distributional identifiability. When all switches are zero, a
single realized alignment stays on one tree, so uniform consistency from one
alignment does not follow from the block-law theorem. The reference program
requires a supplied block distribution or a certified error bound.

For matrix recovery, put `Q = T²`. Its effective rates are `2p_i(1−p_i)`, all
strictly between zero and one half under the stated assumptions. The equality
`Q_xz Q_zy = Q_xx Q_xy` holds exactly when `z` lies coordinatewise between `x`
and `y`. Pairs with only their endpoints in that interval are precisely cube
edges. At any base state, its neighbors define the coordinates, and each
neighbor's original rate is `T_xy / (T_xx + T_xy)`. The reference program also
reconstructs every matrix entry to check the resulting certificate. It takes
`O(K³)` rational arithmetic operations on a dense `K × K` input; `K = 2^r`.
No robustness or polynomial runtime in `r` is claimed.
The companion declaration `cube_transition_mask` equates the matrix entry to
the existing independent-mask mass at the unique XOR mask carrying one state
to the other, so the matrix construction uses the same switching mechanism.
Before this procedure, the program groups identical rows and aggregates each
target class. This removes half-rate coordinates and exposes the non-half
kernel. The final full-matrix reconstruction also checks the half-rate factors.

The published [Alexandrovich–Holzmann–Leister HMM identification theorem
(2016)](https://doi.org/10.1093/biomet/asw001) supplies the transition matrix up
to hidden-state permutation when emissions are distinct and the transition is
ergodic and invertible. Interior non-half binary switches satisfy those
transition hypotheses. That statistical theorem, tree-emission identifiability,
and assigning recovered coordinates to named graph reticulations are external
bridges. The Lean matrix theorem proves its finite algebraic claim directly;
these external bridges are listed separately.

At the endpoints, rates `(1,0)` and `(1,1)` give conjugate kernels under
`(a,b) ↦ (a,a xor b)` despite different rate multisets. This is a matrix
obstruction, not a counterexample respecting a specified phylogenetic
emission family.

## Paper–Lean correspondence

| Paper | Declaration(s) |
|---|---|
| Lemma 1, finite product moment | `product_moment` |
| Theorem 2, duality and bounds | `dual_score`, `centered_factor_bound`, `product_score_bound`, `conditional_score_bound` |
| Theorem 3, path perturbation | `score_perturbation`, `centered_score_perturbation` |
| Proposition 4, observation error | `observable_l1_error` |
| Proposition 5, noisy threshold | `noisy_support_threshold` |
| Lemma 6, independent-switch budget and initial weights | `independent_change_budget`, `heterogeneous_switch_budget`, `independent_initial_mass` |
| Theorem 7, actual RM recovery | `rm_support_recovery`, using `uniform_parent_choices`, `xor_state_zero`, `vertex_switch_budget` |
| Lemma 8, two-step kernel | `cube_transition_square`, `squared_rate_range` |
| Lemma 9, product intervals | `cube_interval_le`, `cube_interval_iff` |
| Theorem 10, canonical cube and coordinates | `square_edge_iff`, `cube_flip_injective`, `square_coordinate_test` |
| Proposition 11, original rate recovery | `edge_rate_recovers` |
| Theorem 12, complete state-permutation characterization | `switching_cube_iff`, with consequence `switching_rates_identifiable` |
| Lemma 13, actual fair-coordinate factor | `half_kernel_formula` |
| Theorem 14, canonical row quotient | `half_rows_iff`, `half_class_size`, `half_aggregate` |
| Theorem 15, all interior rate multisets | `all_interior_rates_identifiable` |
| Proposition 16, endpoint obstruction | `shear_involutive`, `boundary_kernels_conjugate`, `boundary_rates_not_equivalent` |

All declarations are in namespace `IndependentSwitching`. Twenty-four independent
Palomar target headers are generated from the corresponding proof declarations;
the Challenge imports only `Defs`, `RateDefs`, and `HalfDefs`, not the theorem library.

## Reproduce the checks

```bash
python checks/verify.py
python checks/recover.py checks/example.json
python checks/verify_rates.py
python checks/rates.py checks/rate_example.json
python lean/scripts/sync_statements.py --check
```

These commands run exact rational checks and compare source statements. They do
not invoke Lean. The first command reports 9 actual RM target checks, 300
finite-library target checks, and 101 cumulative-XOR histories. The example
recovers two embedded-tree labels and rejects the competing ordinary-tree label.
The matrix checks cover 86 exact cube examples, all selected small-state
permutations, repeated rates, values above and below one half, and dimensions
through five. Another 25 cases verify half-rate classes, quotient entries,
and full reconstruction. The checks also verify the boundary conjugacy and
reject two endpoint examples.

The project pins Lean `v4.37.0-rc1` and Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Verification commands for the build and axiom audit are:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

The pinned Lake build and elaborated axiom audit passed. The Palomar comparator
accepted all 24 targets in both the Lean and NanoDa kernels.
The final ten-page manuscript was rendered and visually checked on every page.
All 24 target statements and the official v0.4 metadata schema passed source checks.
No new axioms or proof placeholders occur in the proof library or Solution. The
Challenge has twenty-four intentional placeholders. Packaging is prepared for review
and submission, but no Palomar acceptance or external submission is claimed.

## Attribution and priority

The question and source model are from [Francis and Moulton (2018)](https://doi.org/10.1016/j.jtbi.2018.03.011).
The product-score argument is elementary finite interpolation. We claim the
specific explicit heterogeneous-switching application and its formal draft,
without claiming a new general interpolation principle or exhaustive priority
review. The coordinate theorem directly proves a weighted-cube rigidity result
specialized to the independent switching kernel. The contemporaneous
[repository PR39](https://github.com/vltanh/phylogenetics-open-questions/pull/39)
treats hidden Markov identification; the additional result here resolves the
remaining coordinate and rate ambiguity after transition recovery. PR39's draft
proof is not used as a verified external theorem.
Prepared with GPT-6 Astra Pro/OpenAI Codex; no original-author endorsement
or independent human review is claimed.
