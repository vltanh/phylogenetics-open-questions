# Detecting inherited rate variation from unaligned sequences

**Draft resolution of `thorne1992.4`.** For every $0\le r<1$ in the inherited TKF92 model, a fragment recursion computes joint likelihoods and class posteriors on a supplied tree. At known positive time, unaligned star samples consistently recover a hidden finite root, its fragment boundaries and realized rates. Replicated sister pairs with shared stems distinguish a homogeneous process from a genuine rate mixture, even for an empty root. The test estimates the indel and substitution parameters it needs. A private insertion prevents uniform recovery of individual modern classes.

[Mathematical note](docs/paper.pdf) · [TeX](docs/paper.tex) · [Exact calculations](check.py) · [Lean statements](lean/palomar/FragmentRates/Solution.lean)

## Which sites carry information?

[Thorne, Kishino and Felsenstein](https://doi.org/10.1007/BF00163848) ask whether several sequences can reveal rate variation when inherited fragments are short. On a supplied tree the [link recursion](https://doi.org/10.1073/pnas.2036252100) with [fixed fragments](https://alexeidrummond.org/assets/publications/2005-lunter-statistical.pdf#page=12) draws one class per homology. For a fragment of length $d$, sum over classes **after** multiplying the class-specific pruning probabilities for all offsets. Restricting the covering emission gives a posterior for an observed residue.

For a fixed hidden ancestor, the length law reveals the fragment count. A statistic recording a centered base indicator by its distances from both ends of the observed word recovers the last fragment, then each preceding fragment. This works for singletons as well as longer fragments. The estimator needs the sampling times. Numerical stability depends on the parameters and root length.

A star cannot reveal a class absent from the root. For replicated sister pairs, a birth before a split can leave a signal in both daughters. The test subtracts the contribution of the surviving ancestral sites and takes the variance of the inferred substitution factors. A birth after the split can instead be private, so additional tips need not yield consistent classification of a modern site.

## Verification

Lean checks finite emission and posterior identities, the link polynomial, uniqueness of the pole, the numerator and indel parameter comparisons, stationary frequency extraction from the cleared identity, and ordered recovery from the normalized observables and empty probability. It checks the variance sum, sister-pair moment identities and risk inequalities under their stated hypotheses. The probability model, tree recursion, derivation of the expected moments, within-group letter recovery and statistical consistency are in the manuscript.

The exact calculations use Python 3.10 or later with assertions enabled. They construct length probabilities and marked coefficients by concatenating independent runs of new fragments. The inverse uses supplied pole and indel parameters and checks the recovered composition and ordered contrasts. The examples include a degree drop at $r=0$ and a positive extension probability of $1/100$. Finite enumeration at a split checks the mixture calculation.

```sh
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The [Challenge](lean/palomar/FragmentRates/Challenge.lean) gives independent statement placeholders for the [comparator](lean/palomar/FragmentRates/comparator.json). The audit covers the library and Solution. The formal list is in reverse fragment order and indices within a fragment count from the right.

| Declaration in `FragmentRatesChallenge` | Mathematical note |
|---|---|
| `letter_at` | Section 4, contrast at a right offset |
| `mark_eq` | Section 4, evaluation at the pole |
| `identify` | Section 4, ordered inverse by induction |
| `one_link` | Section 3, denominator of a link |
| `pole` | Section 3, positive pole |
| `positive` | Section 3, noncancellation |
| `ancestral` | Section 4, inverse from the cleared polynomials |
| `rate_base` | Section 4, rate and group from the contrast |
| `class_sum` | Section 2, sum over class assignments |
| `covering` | Section 2, covering emission constraint |
| `posterior` | Section 2, posterior normalization |
| `terminal` | Section 7, private insertion risk |
| `reference` | Section 7, ordering of reference probabilities |
| `concentration` | Section 5, summing covariance bounds |
| `eval_length` | Section 4, clearing the normalized length function |
| `eval_mark` | Section 4, clearing the normalized marked function |
| `observed` | Section 4, identification on an infinite grid with known link parameters |
| `log_bounds` | Section 3, logarithmic secant bounds |
| `death_order` | Section 3, survival monotonicity |
| `leading_order` | Section 3, strict leading magnitude comparison |
| `unique_pole` | Section 3, pole and multiplicity in a reduced rational function |
| `background` | Section 3, stationary probability from the pole identity |
| `link_top` | Section 3, degree of each link numerator |
| `numerator` | Section 3, degree and leading magnitude for positive extension |
| `singletons` | Section 3, degree bound at zero extension |
| `parameters` | Section 3, parameter uniqueness from pole, empty mass and leading statistic |
| `centered` | Section 6, root diagonal term |
| `inserted` | Section 6, diagonal sum for new bases |
| `cherry` | Section 6, normalization of the pair moment |
| `variance` | Section 6, mixture variance identity |
| `detect` | Section 6, strict variance criterion |
| `mixture` | Section 6, inversion of moments |
| `double_time` | Section 6, empty root with doubled time |
