# Likelihood calculator

Run `python3 -B checks/msci.py checks/loci.json --digits 8` on the [example](../checks/loci.json). No installed packages or network connection are required. The [parser](../checks/msci_model.py) reads a JSON object with `network`, `loci` and `models`. Use distinct object keys, nonempty names and finite numbers. Integers, decimal numerals and quoted fractions such as `"3/7"` are exact. Probability weights must sum to one exactly.

## Network

The network has `epochs`, `root` and `root_theta`. Each epoch is an object with the fields below, in order of increasing age starting at sampling time.

| Field | Interpretation |
| --- | --- |
| `duration` | Nonnegative length of the epoch in units of expected substitutions per site at the reference rate |
| `theta` | Map from current population to positive scaled size, giving pair hazard $2/\theta$ |
| `parents` | Map from each of the current populations to its older population or pulse rule |

A parent name is a deterministic transition. A pulse such as `{"id":"H","left":"L","right":"R"}` assigns a unique identifier to this event and sends lineages left with probability $P_H$, otherwise right. The parents must be distinct and must exist in the next epoch. All rules at one boundary act simultaneously. A zero-duration epoch can encode another event at that time. Give each pulse its own identifier even if its inheritance distribution matches that of another pulse.

Every parent at the last boundary is `root`. The root population continues indefinitely with positive scaled size `root_theta`. Use `"epochs":[]` for a single population. Unsampled populations are allowed.

## Loci

Each entry of `loci` has a distinct `name`, a `stratum`, a list of sampled `populations`, and an equally long list `dna` of complete nonempty aligned ACGT strings. Each string represents one sampled sequence. Repeat a population name to take more samples from it. All samples are contemporaneous. The optional positive `mutation` multiplier defaults to one. It multiplies the branch substitution rate, leaving the coalescence clock unchanged.

A locus shares one genealogy across its sites. Use different loci for conditionally independent blocks. Scores depend on these choices. Splitting a block into columns and declaring them independent loci changes both the genealogy and the inheritance model.

## Candidate laws

Each model has a distinct `name`, a positive `prior` and a `strata` map covering all sampled strata. Priors on the models sum to one. Each stratum entry is a nonempty list of components with positive `weight` summing to one and a `pulses` object. Every component specifies a fixed value in $[0,1]$ or a beta law with positive shapes for each pulse. Use `"pulses":{}` for a network without pulses.

For example, a stratum with correlated local effects across pulses `X` and `Y` can have the value

```json
[
  {"weight":"1/3","pulses":{"X":{"beta":[1,7]},"Y":"1/4"}},
  {"weight":"2/3","pulses":{"X":{"beta":[7,1]},"Y":"3/4"}}
]
```

Draw a class once per locus from this list, and then draw the probabilities independently within the chosen component. All lineages at the pulse share the probability for that locus. This represents dependence between pulses through the shared class. The genome-wide model is shared across loci.

## Reading results

- `evidence` is the marginal probability of the input alignments under the prior on models.
- `models` reports the product of locus likelihoods and the posterior model weight for each candidate.
- `loci` gives model-specific likelihoods and, for each pulse, the posterior mean, second raw moment and variance of the local inheritance probability. These local moments average over models conditional on all data.
- Each reported numerical interval contains lower and upper decimal strings rounded outwards. `--digits` sets the requested decimal precision, with additional places for small positive values. Interpret the bounds as arithmetic enclosures. The posterior variance describes statistical uncertainty.

Use `--terms` to include the exact conditional likelihood expansion at each locus. Each record has rational strings `coefficient` and `exposure`, and an array `counts` of pairs in `pulse_order`. Its contribution is
$$
 c e^{-u}\prod_i p_i^{a_i}(1-p_i)^{b_i},
$$
where $c$ is the coefficient, $u$ the exposure and $(a_i,b_i)$ the left and right counts. The full conditional likelihood is the sum over these records. Coefficients can be negative. Evaluate the entire expression before clipping a numerical interval to probability bounds. The [exact evaluator](../checks/msci_exact.py) substitutes joint routing moments and adds powers at designated pulses for posterior moments.

## Resource costs

The algorithm targets small samples. A site with $N$ sequences uses $4^{N-1}$ character assignments. Profile convolution, population-labelled partitions, routes and distinct exponential exposures can all be large. The implementation uses recursive evaluation, arbitrary-precision fractions and memoization. Runtime, memory, recursion depth and integer conversion limits depend on the input and Python environment. The example is synthetic and is intended for checking the input format and numerical interpretation.
