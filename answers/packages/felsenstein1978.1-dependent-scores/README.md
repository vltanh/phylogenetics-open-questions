# Parsimony and compatibility with dependent blocks of characters

For a stationary irreducible finite hidden chain with conditionally independent blocks, a fixed tree uniquely minimizes an additive integer cost with probability tending to one exactly when every rival has strictly greater mean block cost. Failure probabilities are then summable. Rooted irreversible and unrooted multistate examples reverse the parsimony and compatibility choices at fixed marginal branch probabilities. Joint edge-change bounds give a sufficient condition on larger trees.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/felsenstein1978.1.json) · [Published comparisons](../felsenstein1978.1-consistency-extensions/README.md)

## Which tree wins?

A tie counts as a failure of unique recovery. A strict expected advantage against each rival gives summable error probabilities. In the hidden Markov model the expected cost averages the conditional scores over the stationary categories. Substitution of average branch probabilities can produce the opposite choice. The examples use both rooted irreversible scores and unrooted unordered scores.

## Reproduction

Run `python3 -B check.py` for rational enumeration of the rooted and quartet examples and a finite hidden-state recursion. The [exact tables](results.json) give support differences for slow, fast, constant and mixed parameters in that order. The key `0` denotes the rooted tree. The keys `2` and `4` give the unrooted results by alphabet size. The `rooted` table lists unique wins for the true tree and its rivals followed by the tie probability, indexed by persistence and sequence length.

Run `python3 -B yang.py` with NumPy and SciPy to check the [numerical grid](yang.json) for Yang’s Tree 3A. Rows give the model, transition multiplier, gamma shape and support probabilities for the true, long-pendant and remaining split. A null shape denotes a constant rate. The calculation uses normalized generators and equal-probability categories with conditional mean rates.

## Verification

[Score paths](lean/DependentScores/Compare.lean) · [Hidden emissions](lean/DependentScores/Hidden.lean) · [Tie bounds](lean/DependentScores/Boundary.lean) · [Quartet scores](lean/DependentScores/Quartet.lean) · [Examples](lean/DependentScores/Examples.lean) · [Edge bounds](lean/DependentScores/Trees.lean)

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The audit covers the library and [Solution](lean/palomar/DependentScores/Solution.lean). The independent [Challenge](lean/palomar/DependentScores/Challenge.lean) contains statement placeholders.

The formal probability criterion uses a unit margin, equivalent to strict victory for integer costs. The paper derives almost sure consequences, interprets edge histories and relates a missing split or clade to single-change costs. The finite examples and numerical study have separate scripts.

## Proof map

| Declaration in `DependentScoresChallenge` | Manuscript or source |
|---|---|
| `corrector` | Section 2, existence of a Poisson correction |
| `cumulative` | Section 2, accumulated cost and stationarity |
| `run_last` | Section 2, accumulated cost and stationarity |
| `total_mean` | Section 2, moments of the centered sum |
| `second` | Section 2, moments of the centered sum |
| `fourth` | Section 2, moments of the centered sum |
| `strict_bound` | Section 2, strict-gap error bound |
| `quadratic_tail` | Section 2, strict-gap error bound |
| `boundary_lower` | Section 3, equal mean costs |
| `boundary_upper` | Section 3, equal mean costs |
| `boundary_prob` | Section 3, equal mean costs |
| `no_variance` | Section 3, equal mean costs |
| `strict_success` | Sections 2 and 3, summability and limit for one rival |
| `strict_loss` | Sections 2 and 3, summability and limit for one rival |
| `criterion` | Sections 2 and 3, summability and limit for one rival |
| `consistency` | Sections 2 and 3, summability and limit for one rival |
| `bridge` | Theorem 1, path recursion, projection and criterion |
| `one_rival` | Theorem 1, path recursion, projection and criterion |
| `sandwich` | Theorem 1, path recursion, projection and criterion |
| `score_criterion` | Theorem 1, path recursion, projection and criterion |
| `summable_risk` | Theorem 1, path recursion, projection and criterion |
| `mixture` | Theorem 1, conditional emission reduction |
| `hidden_model` | Theorem 1, conditional emission reduction |
| `lift_poisson` | Theorem 1, conditional emission reduction |
| `hidden_consistency` | Theorem 1, conditional emission reduction |
| `quartet_min` | Section 4, Fitch score and compatibility on quartets |
| `quartet_scores` | Section 4, Fitch score and compatibility on quartets |
| `pair_law` | Section 4, match probabilities and vote differences |
| `support_gap` | Section 4, match probabilities and vote differences |
| `rival_gap` | Section 4, match probabilities and vote differences |
| `triple_scores` | Section 4, rooted triple votes and symmetric quartet contrasts |
| `triple_law` | Section 4, rooted triple votes and symmetric quartet contrasts |
| `multistate` | Section 4, rooted triple votes and symmetric quartet contrasts |
| `reversal` | Section 5, signs of support differences under fixed and mixed parameters |
| `one_change` | Theorem 2, penalty and edge-change bounds |
| `penalty` | Theorem 2, penalty and edge-change bounds |
| `history_gap` | Theorem 2, penalty and edge-change bounds |
| `independent_bound` | Theorem 2, penalty and edge-change bounds |
| `small_tree` | Theorem 2, penalty and edge-change bounds |
