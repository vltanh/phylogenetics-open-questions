# Conditional neutrality tests for linked haplotypes under size change

The finite transmission law accounts for donor switches, mutation and arbitrary prescribed population sizes. A grid of plausible histories and rates gives a conditional level guarantee and a lower bound on power relative to the full optimum. With unknown founding probabilities in a binary linked model, exact similarity forces a constant count test. For samples with two haplotypes a fair pair bounds the high entropy tail under mixtures of independent draws. In a bottleneck model the draft gives a sharp bound over a range of rates and an optimal entropy test.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/ewens1972.5.json) · [Published comparisons](../ewens1972.5-linked-changing-size/README.md)

## Testing a specified model

The level and power statements condition on the observation rule. The grid argument requires uniform bounds on path probabilities. For sampling from a random frequency vector, conditional on observing two types, the high entropy tail is largest for a fair pair. Section 5 gives a sharper rule for a particular bottleneck with mutation and a donor switch. A different neutral history can produce the signal tested there.

## Reproduction

Run `python3 -B check.py` with Python 3.10 or later. The program enumerates ordered bottleneck populations and observed samples, checks the grouped formulas and computes the polynomial certificate by interpolation. It compares the rational values with [results.json](results.json). In each case `event` is the probability of observing two distinct haplotypes and `balanced` is the conditional probability of equal counts. The rows and columns in `bernstein` use increasing indices for $x$ and $y$, respectively. The power uses the fair pair as the alternative.

## Verification

[Sampling](lean/LinkedNeutrality/Mix.lean) · [Ranks](lean/LinkedNeutrality/Ranks.lean) · [Rate bounds](lean/LinkedNeutrality/Rates.lean) · [Robust tests](lean/LinkedNeutrality/Robust.lean) · [Founders](lean/LinkedNeutrality/Founders.lean) · [Pair order](lean/LinkedNeutrality/Center.lean) · [Polynomial certificate](lean/LinkedNeutrality/Envelope.lean) · [Sharp bound](lean/LinkedNeutrality/Sharp.lean)

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The audit covers the library and [Solution](lean/palomar/LinkedNeutrality/Solution.lean). The independent [Challenge](lean/palomar/LinkedNeutrality/Challenge.lean) contains statement placeholders.

The paper derives the word multiplicities, identifies model probabilities and proves exchangeability for accepted simulations. The Lean proofs use the finite laws, rank symmetry and exact grouped formulas. The published sampling laws and simulations are external inputs.

## Proof map

| Declaration in `LinkedNeutralityChallenge` | Manuscript or source |
|---|---|
| `laws` | Section 1, conditioning and reporting |
| `conditional_score` | Section 1, conditioning and reporting |
| `sum_push` | Section 1, conditioning and reporting |
| `push_law` | Section 1, conditioning and reporting |
| `push_select` | Section 1, conditioning and reporting |
| `mix_valid` | Section 2, preservation under mixing |
| `remove_common` | Section 1, conditioning and reporting |
| `iid_law` | Section 1, independent children and latent states |
| `mixture_law` | Section 1, independent children and latent states |
| `forward` | Section 1, independent children and latent states |
| `weighted_tail` | Section 1, independent children and latent states |
| `conservative` | Section 1, inclusive tail and rank bounds |
| `rank_count` | Section 1, inclusive tail and rank bounds |
| `monte_carlo` | Section 1, inclusive tail and rank bounds |
| `transform` | Theorem 1, odds correction and sharp additive bound |
| `tight` | Theorem 1, odds correction and sharp additive bound |
| `invert` | Theorem 1, odds correction and sharp additive bound |
| `odds` | Theorem 1, odds correction and sharp additive bound |
| `rate_paths` | Section 2, path weights and reporting |
| `factor_push` | Section 2, path weights and reporting |
| `factor_select` | Section 2, path weights and reporting |
| `optimum` | Theorem 1, conditional level and power |
| `corrected` | Theorem 1, conditional level and power |
| `power_guarantee` | Theorem 1, conditional level and power |
| `complete_counts` | Theorem 2, count completeness on a box |
| `recombine` | Theorem 2, binary transmission and inverse |
| `mutate` | Theorem 2, binary transmission and inverse |
| `diagonal` | Section 5, offspring law at a fixed bottleneck frequency |
| `recover` | Theorem 2, binary transmission and inverse |
| `linked_complete` | Theorem 2, similarity under unknown founders |
| `inward` | Theorem 3, ordering and pair comparison |
| `center` | Theorem 3, ordering and pair comparison |
| `ewens_balance` | Section 1, conditional Ewens probability |
| `balance_bound` | Section 4, pair bound at sample size four |
| `balance_sharp` | Section 4, equality for a fair pair |
| `base_value` | Section 5, exact conditional probabilities |
| `mutation_value` | Section 5, exact conditional probabilities |
| `crossing_value` | Section 5, exact conditional probabilities |
| `size_value` | Section 5, exact conditional probabilities |
| `dependence` | Section 5, exact conditional probabilities |
| `restricted_uniqueness` | Section 5, similarity at fixed size and donor rate |
| `best_balance` | Theorem 4, optimal power among entropy tests |
| `rectangle_bound` | Theorem 4, polynomial certificate |
| `positive_event` | Theorem 4, positive event and attained bound |
| `worst_case` | Theorem 4, positive event and attained bound |
