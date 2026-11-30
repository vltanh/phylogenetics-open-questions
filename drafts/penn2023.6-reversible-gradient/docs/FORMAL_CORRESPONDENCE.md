# Exact paper–Lean correspondence

All Lean statements below are **source-reviewed drafts, not kernel-verified results**.
The proof development and standalone Solution contain no proof holes or newly declared
axioms. Intentional `sorry` placeholders occur only in the independent Challenge.

| Paper result | Lean declarations | Matching proof content |
|---|---|---|
| Lemma 2.1, uniform inversion | `scale_bounds`, `unstage_stage`, `stochastic_recovery`, `valid_reversible` | A two-element partial sum is at most the stochastic row sum; divide only by positive old-pair multipliers. The diagonal multiplier is defined as one. |
| Lemma 3.1, local differential | `scale_derivative`, `fresh_derivative`, `stage_derivative` | Actual scalar `HasDerivAt` statements for arbitrary input curves, using product and sum rules. |
| Lemma 3.1, adjoint identity | `stage_adjoint_identity`, `compressed_state_adjoint` | Expand the finite sums and collect input-state and row-direction coefficients. Add directed adjoints to obtain each unordered-pair adjoint. |
| Theorem 3.2, full gradient | `reverse_pairing`, `eval_curve_derivative`, `objective_curve_derivative`, `affine_zero`, `affine_curve_derivative`, `full_directional_derivative`, `ppair_basis`, `full_gradient` | Recursive inverse-based reverse evaluation is paired with the concrete forward differential; induction cancels all intermediate differentials, and coordinate basis directions yield every partial derivative. No gradient-correctness or recovery hypothesis is assumed without proof. |
| Formal-model paragraph after Theorem 3.2 | `stage_diagonal`, `stage_symmetric`, `eval_diagonal`, `eval_symmetric`, `compressed_state_adjoint` | Zero diagonal and symmetry are preserved; the directed model compresses to the paper's pair adjoint. |
| Proposition 4.1, finite work and storage identities | `leaf_count`, `pair_visits_exact`, `row_visits_exact`, `dense_storage_bound` | Recursive finite counts are the exact binomial coefficients; the stated full-matrix scalar-cell inequality holds for n ≥ 2. The paper's constant-work loop argument establishes the arithmetic big-O conclusion; no machine cost semantics or Python refinement theorem is asserted. |
| Lemma 5.1, normalized and log derivatives | `normalization_derivative`, `normalization_pairing`, `centered_row_dot`, `softmax_row_sum_zero`, `log_directional_derivative` | Quotient rule, exact finite-sum coefficient collection, row-constant cancellation, softmax sum-zero identity, and actual logarithmic chain rule for the full objective. |

## Canonical definitions

`Defs.lean` is the single canonical source for all definitions. Leaf types start with
`Fin 2` and grow by `Option`; parameters grow by a product with one new row. `eval`,
`tangent`, and `reverse` are concrete recursions, and `reverse` accepts only the current
state and adjoint, not an earlier-state list. `Coord` and `basis` express actual coordinate
partial derivatives. The initial off-diagonal constant is arbitrary, thus including both
rooted `1/4` and unrooted `1/2` cases.

The formal matrix state includes both directions and a diagonal, with the old diagonal
retained rather than multiplied by a possibly zero factor. Starting from zero diagonal,
it remains zero. This is the same pair recurrence. The formal reverse recursion can produce
irrelevant diagonal adjoints; they never contribute to row derivatives or objective values.

The paper's polynomial extension is literal: rows need not remain normalized along a
coordinate perturbation. `full_gradient` assumes valid rows only at the base point, derives
all inverse denominators from that assumption, and asserts the ambient derivative of this
extension. The graph enumeration comparison subtracts a reference entry within each row
because the unnormalized tree-mixture polynomial has a different off-simplex extension.

## Deliberate boundaries

The source paper's identification with expected tree path weights is cited background.
It is not silently replaced by an assumed theorem inside the new reverse-gradient proof.
The graph encoder itself, a Python-to-Lean refinement, low-level allocation costs, rounding
error, and a proof of the standard softmax Jacobian are not formalized here. The numbered
softmax statement is precisely the sum-zero identity. The paper presents the ordinary
softmax Jacobian formula as a standard parameterization fact.

`sync_palomar.py` assembles the standalone Solution verbatim from the proof modules and
copies every public theorem signature into the independent Challenge. Both have identical
canonical definitions under `ReversibleGradMEChallenge`; neither imports the other. Static
checks compare all generated text and require the exact comparator target list.
