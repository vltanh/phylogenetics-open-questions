# Finite-block recovery with heterogeneous recombination

**Question:** `francis2018-identifiability.3` (Francis–Moulton, 2018).

**Result:** an explicit finite-block support test extends the small-switching
identifiability argument to unknown, unequal reticulation-specific switch
probabilities and competing networks with different reticulation counts bounded
by `R`. Zero switching probabilities are allowed, with the source model's uniform
initial parent assignment retained.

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
- [Exact reference estimator](checks/recover.py), [checks](checks/verify.py), and
  an [actual three-taxon RM example](checks/example.json).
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

**Remaining open here:** unrestricted switching probabilities, joint recovery of
the individual switch and mutation parameters, root-adjacent reticulations,
general network reconstruction from a recovered emission set, and practical
polynomial-time library enumeration. The catalogue question remains **partial**.

The result is distributional identifiability. When all switches are zero, a
single realized alignment stays on one tree, so uniform consistency from one
alignment does not follow from the block-law theorem. The reference program
requires a supplied block distribution or a certified error bound.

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

All declarations are in namespace `IndependentSwitching`. Nine independent
Palomar target headers are generated from the corresponding proof declarations;
the Challenge imports only `Defs`, not the theorem library.

## Reproduce the checks

```bash
python checks/verify.py
python checks/recover.py checks/example.json
python lean/scripts/sync_statements.py --check
```

These commands run exact rational checks and compare source statements. They do
not invoke Lean. The first command reports 9 actual RM target checks, 300
finite-library target checks, and 101 cumulative-XOR histories. The example
recovers two embedded-tree labels and rejects the competing ordinary-tree label.

The project pins Lean `v4.37.0-rc1` and Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Future verification commands are:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

**Verification status:** mathematical/source review and exact checks completed;
Lean compilation, kernel checks, and the Palomar comparator have **not** been run.
No new axioms or proof placeholders occur in the proof library or Solution. The
Challenge has nine intentional placeholders. Packaging is prepared for review
and submission, but no Palomar acceptance or external submission is claimed.

## Attribution and priority

The question and source model are from [Francis and Moulton (2018)](https://doi.org/10.1016/j.jtbi.2018.03.011).
The product-score argument is elementary finite interpolation. We claim the
specific explicit heterogeneous-switching application and its formal draft,
without claiming a new general interpolation principle or exhaustive priority
review. Prepared with GPT-6 Astra Pro/OpenAI Codex; no original-author endorsement
or independent human review is claimed.
