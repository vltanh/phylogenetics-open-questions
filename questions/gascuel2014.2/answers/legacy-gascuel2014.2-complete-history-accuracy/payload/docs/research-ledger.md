# Research ledger

## Established in this draft

1. An explicit compatible-assignment model includes every hidden internal state and the hidden degree-two root.
2. Constructive Fitch optimality yields the pointwise maximum joint mass, including `p=0`, `p=1/2`, and tied minimizers.
3. The classical weighted score enumeration is re-derived with an associative two-component product and credited to Steel 1993.
4. Combining the preceding facts gives exact topology-independent Bayes complete-history accuracy, a scalar recurrence, a two-root formula, and a matrix-power evaluator.
5. Given fixed observed leaves, the complete endpoint-change record is injective in hidden assignments; infeasible records have zero success. Deterministic and randomized edge-record predictors obey the same upper bound, attained deterministically.
6. The root obeys `(5/4)p² ≤ 1−R ≤ 5p²`, and `(1−p)R^(n−1) ≤ P_n ≤ R^(n−1)`.
7. On `p≤1/10`, `|log P_n+5np²|≤20np³+3p`.
8. The full critical window is `exp(−5λ)` when `np²→λ`, with consistency iff `np²→0` and vanishing success iff `np²→∞`.

The proof connects actual assignments to these scalar results; the accuracy recurrence is not assumed as a probability model. Classical background is clearly separated from the claimed exact-accuracy and sharp-threshold consequence.

## Routes explored and stopped

An initial local-obstruction/Poisson route tried to classify nearby pairs of changed edges and unique parsimony failures. It was abandoned after the exact score-polynomial route eliminated the need for a cluster argument. A tentative constant for **unique** parsimony was not established and is not claimed anywhere in the package. The probability of unique correctness differs from correct MAP tie handling.

We considered a general hidden-tree dynamic-programming framework, but that would overlap standard pruning and prior repository work. The final result is an exact closed family law and threshold, not a repackaged generic recurrence.

## Strengthening completed

The result was extended from a rare-change sufficient condition to all `n` and all `p∈[0,1/2]`, all rooted binary shapes, randomized estimators, complete edge indicators, a closed form, a finite error bound, and both directions of the threshold criteria. The central limit statements were added to the Lean draft rather than left only as handwritten consequences.

## Remaining open / outside the claim

- Heterogeneous edge probabilities and nonuniform root priors.
- Three or more states, where Steel 1993 already notes that score-distribution shape invariance can fail.
- Exact probability of **unique** correct parsimony, a different target from Bayes success.
- Partial edge-loss functions or correlated sequence characters.
- Unknown model/tree parameters, indels, and continuous-time mutation counts/times.

No claim is made that the broad catalogue question is closed. The scoped theorems are **Claimed**; catalogue status is **Partial**.
