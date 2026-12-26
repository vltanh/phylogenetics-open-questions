# Sequential parsimony confidence sets with variable-site sampling

**Draft resolution of `felsenstein1981.4` and `cavender1978.5`. Partial answer to `cavender1978.2`.** Under stationary equal-input evolution with frequencies $\pi$, put $b=\sum_s\pi_s^2(1-\pi_s)$ and $v=1-\sum_s\pi_s^3$. The sharp probability of ever excluding the true quartet or ever selecting a wrong winner by prescribed positive parsimony margins is the corresponding Bernoulli count crossing probability, with success parameter $b$ for all sites or $b/v$ for sites conditioned to vary on the quartet when retention has positive probability. The sharp frequency-free parameters are $1/4$ and $1/3$. An explicit boundary permits arbitrary stopping. Simultaneous quartet tests give confidence sets on finite trees. A finite recursion gives exact joint risk for fixed frequencies and history-dependent edge parameters.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Calibration](calibrate.py) · [Checks](check.py) · [Lean statements](lean/palomar/SiteFilter/Solution.lean)

## Sampling and inspection

Felsenstein reports least-favorable wrong-support probabilities of $3/16$ per site and $1/5$ per varying site for symmetric nucleotide quartets without a molecular clock. Table 1 gives finite critical margins for the most parsimonious tree against its runner-up at the 95% level. [Felsenstein (1988), pp. 538 and 539](https://doi.org/10.1146/annurev.ge.22.120188.002513)

For a symmetric DNA quartet, reusing the nominal 5% cutoff at sample sizes 2 and 5 gives a worst-case chance of error $70911/1048576$, approximately 6.76%. The crossing recursion evaluates a whole schedule. The geometric boundary controls every inspection even without a preset stopping time. These probabilities concern all sites or sites sampled conditional on variation. If only parsimony-informative sites are retained, every one can favor the wrong split.

The [fixed-sample quartet analysis](../felsenstein1981.4-quartet-confidence/README.md) gives the all-column calibration and the cut inequalities used here. The [paired-site method](../cavender1978.5-sequential-quartet-evidence/README.md) optimizes growth of sequential evidence for a binary contrast. The margin rule in this manuscript uses individual character counts.

## Exact calculations

The command reads rational frequencies, a fixed sample size `n` and optional `alpha`, `varying` and `schedule` fields. A schedule lists the minimum margin at each successive inspection. A margin exceeding the current number of sites disables that look.

```sh
echo '{"pi":["1/4","1/4","1/4","1/4"],"n":5,"schedule":[2,2,4,5,3]}' | python3 -B calibrate.py
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

Use `boundary` to generate successive thresholds. The function `joint` takes tree edges, the leaf labels, quartets ordered to display the true split in the first and last pairs, frequencies and a finite schedule. It computes the supremum over history-dependent edge choices. With `varying=True` the entire tree must vary at every retained site. Running time can be exponential. See [check.py](check.py) for an example comparing the recursion with direct Markov draws on a five-leaf tree.

## Verification

Lean proves the quartet score and pattern identities, the all-site and varying-site bounds, finite crossing domination and sharpness in the boundary experiment, the single-inspection recurrence, the geometric bound on every finite prefix, the union bound and finite optimization over cut actions. The manuscript identifies the biological and history laws and proves the limiting arguments. The numerical table and joint examples are checked in Python.

[Challenge](lean/palomar/SiteFilter/Challenge.lean) contains the statement placeholders for the [comparator](lean/palomar/SiteFilter/comparator.json). The audit covers the library and Solution.

| Declaration in `SiteFilterChallenge` | Manuscript |
|---|---|
| `minimum` | Lemma 1, interior-state minimum |
| `contrast` | Lemma 1, split score and support |
| `patternMass` | Theorem 2, support probabilities from color assignments |
| `bound_le_quarter` | Theorem 2, universal all-site rate |
| `singleton_wrong_le_bound` | Theorem 2, separate marked components |
| `compatible_wrong_pairs` | Theorem 2, crossing paths |
| `cut_classification` | Theorem 2, cut cases |
| `conditional_wrong_le` | Theorem 2, wrong support per cut |
| `boundary_wrong_mass` | Theorem 2, boundary cut |
| `site_wrong_le` | Theorem 2, mixture over cuts |
| `components` | Theorem 2, minimum component count |
| `third` | Theorem 2, cubic inequality |
| `rate_le` | Theorem 2, universal varying-site rate |
| `active` | Theorem 2, variation on active cuts |
| `selected` | Theorem 2, conditioning on retention |
| `attain` | Theorem 2, conditional sharpness |
| `uniform` | Theorem 2, DNA and binary rates |
| `allDNA` | Theorem 2, all DNA sites |
| `varyingDNA` | Theorem 2, varying DNA sites |
| `dnaBoundary` | Theorem 2, DNA boundary realization |
| `support` | Section 2, necessary wrong count |
| `onlyFirst` | Section 2, margin with one possible winner |
| `rangeCross` | Theorem 3, range of continuation values |
| `monotoneCross` | Theorem 3, monotonicity in prior successes |
| `safe` | Theorem 3, history-dependent crossing bound |
| `sharp` | Theorem 3, equality for the crossing test |
| `binaryWitness` | Theorem 3, attainable margin events |
| `simultaneous` | Theorem 5, joint exclusion probability |
| `singleLook` | Section 3, binomial recurrence |
| `fiveSites` | Section 3, finite DNA thresholds |
| `reweight` | Proposition 6, conditioning a mixture |
| `upperPolicy` | Proposition 6, policy upper bound |
| `optimalPolicy` | Proposition 6, deterministic maximizing cuts |
| `envelope` | Theorem 4, geometric envelope |
| `anytime` | Theorem 4, arbitrary finite prefixes |
