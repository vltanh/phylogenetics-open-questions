# Verification record

## Source conventions

[Slatkin and Pollack](https://doi.org/10.1534/genetics.105.049593) use species tree concordance with one chromosome from each species. The internal population is S4. Their threshold tests whether five percent of the initial excess conditional probability remains. The manuscript uses the same relative threshold with a map parameter that reaches independence in the limit. The finite neutral baseline uses haploid generations. The older root resolves ties by an exchangeable vote. The source does not specify a full chromosome selection model.

[Dutheil and colleagues](https://doi.org/10.1371/journal.pgen.1005451) report alternative quantitative evidence in their ancient sweep simulations. They measure a region with less than five percent incomplete lineage sorting. [Munch and colleagues](https://doi.org/10.1093/molbev/msw199) examine nonconcordant genealogies along genomes. [Schweinsberg and Durrett](https://doi.org/10.1214/105051605000000430) analyze linked-locus partitions in a Moran model. Their logarithmic recombination scale supplies context for the binomial reproduction calculation.

## Mathematical checks

* The sweep and neutral laws have the same refresh mechanism along the chromosome. Neutral central conditioning changes the joint law of the rows. The neutral excess is computed from covariance under the unconditioned law. The swept excess uses the failure probability averaged over the selected maps and entrance pairs.
* Under joint row exposure, a pair contrast has nonzero product expectation only against the same unordered edge. In the ancestral population the root mark contributes separately on triple collisions. Keeping that term permits a bound uniform in the root depth.
* The neutral contiguous width is bounded through the Dirichlet energy of a stopped process. The swept bound controls the distinct entrance pairs over a grid and passes to the killed equation using its derivative at zero. This step accounts for possible gaps between markers on a finite grid.
* The binomial drift bound uses a positive correction at extinction. The block estimate for the marker upper bound treats both carrier and noncarrier frequencies. The chance of excessive growth is bounded before conditioning on fixation. The lower comparison needs only a common founder in the window.
* The unbounded ancestral population uses a coupling that resolves all triples on each compact interval. A separate fixed event forces discordance by the first ancestral generation and gives geometric domination of the reach tails. The analytic transfer is in [Infinite](../lean/SweepTracts/Infinite.lean).
* Under independent capture the interval is open at its endpoints. After each boundary the neutral residual starts at the boundary itself. Stationarity gives a one-sided marginal identity. Conditional independence of the two residuals requires the additional Markov hypothesis in the conditional transform calculation.

## Arithmetic tests

[chromosome.py](chromosome.py) evaluates every binary assignment of the parental and tie rows in the small example. It follows both paths through the raw maps, compares the refresh rates with the projected generator, and applies the row kernels directly to the agreement function at rational retention probabilities. It solves the killed equations over the rationals and substitutes the solutions in the raw generator. Alternating Taylor bounds certify the rounded threshold values in the figure. A separate check enumerates binomial trajectories and averages over compatible focal maps to compare full parental draws with the stopped-pair recursion.

[verify.py](verify.py) checks the independent capture covariance by enumerating joint binary outcomes. It checks the conditional transform and its mean by direct solution and differentiation of the two-state resolvent.

## Kernel and manuscript checks

The [formalization map](../docs/FORMALIZATION.md) identifies the definitions and target statements. The Challenge contains deliberate proof placeholders. The Solution imports the proof library. The declaration audit restricts dependencies to `propext`, `Classical.choice` and `Quot.sound`. Comparator uses Lean, verified Con-Ron and NanoDa on fresh exports. The route check compares numbered proof references in the TeX source with dependencies extracted from the Lean proofs. The [local commands](../SUBMISSION.md) include source and manuscript checks.
