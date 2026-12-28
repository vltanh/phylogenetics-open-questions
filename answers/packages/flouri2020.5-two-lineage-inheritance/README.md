# Locus-specific introgression in the multispecies coalescent

[Manuscript](docs/paper.pdf) · [Source](docs/paper.tex) · [Lean statements](lean/palomar/InheritanceMoments/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

The [reference program](checks/msci.py) fits models of locus-specific introgression to DNA alignments on a specified network. Each locus draws one inheritance probability per pulse, shared by its ancestral lineages. A genomic stratum can specify a different distribution for a candidate barrier to introgression. See the [model discussion](docs/source-audit.md) for the connection to [Flouri et al. (2020)](https://doi.org/10.1093/molbev/msz296).

## Try the synthetic example

The calculator uses only the Python standard library. Run from this directory with Python 3.12 or later.

```sh
python3 -B checks/msci.py checks/loci.json --digits 8
python3 -B checks/msci.py checks/loci.json --terms
```

[The input](checks/loci.json) samples a hybrid population and a donor. The model candidates have equal prior weights. The barrier model has a lower mean inheritance probability at the Island locus. Their posterior probabilities, rounded here, are

| Model | Neutral loci | Island locus | Posterior |
| --- | --- | --- | --- |
| Fixed | 1/2 | 1/2 | 0.19154 |
| Variable | Uniform | Uniform | 0.29887 |
| Barrier | Uniform | Beta(1,7) | 0.50960 |

Averaging over the model posterior gives inheritance means of 0.65467 at West, 0.46954 at East and 0.26041 at Island. These are illustrative calculations on synthetic data. Differential introgression alone cannot identify a selective mechanism.

The [input and output guide](docs/usage.md) describes multiple pulses, mixtures, the network format, local posterior variance and the exact likelihood expansion. The [independent checks](checks/verify_msci.py) compare likelihoods to a backwards coalescent calculation on DNA words.

## Results and limits

At fixed demography the algorithm sums over labelled routing histories and integrates genealogy times. The [character calculation](lean/InheritanceMoments/Tree.lean) works on whole blocks sharing one genealogy. A same-population merger strictly decreases the combined loss rate, so [waiting-time integration](lean/InheritanceMoments/Epoch.lean) yields finite exponential sums. For rational inputs the counts, coefficients, exposures and beta moment multipliers are exact. Decimal outputs are outward enclosures.

If the random effect at a pulse is independent of those at other pulses and no more than $n$ lineages arrive there, its first $n$ moments determine its contribution to the likelihood. The [sequence design](lean/InheritanceMoments/Design.lean) gives a sharp converse for suitable known rates and arm lengths. A donor and $k$ hybrids contribute a product of pair contrasts at $k$ sites on one genealogy. For $1\le k\le n$, their expectations identify the moments through order $n$. These claims concern exact distributions. Finite alignments can still be weakly informative.

A [quadrature wrapper](checks/likelihood_wrapper.py) accepts a compatible fixed-probability locus evaluator when at most two choices are possible. Both its nodes can be kept strictly interior if the first moments satisfy $m_1^2<m_2<m_1$.

The reference implementation for flouri2020.5 uses contemporaneous samples, one genealogy per locus, conditional independence across loci, finite epochs with pair hazard 2/θ, and a Jukes–Cantor clock. It treats demography and strata as supplied inputs. The information bound concerns arbitrary inheritance laws and the recovery theorem uses explicit lag and survival hypotheses.

Lean proves the routing and continuous-history reductions, beta and mixture moments, character calculation on a fixed genealogy, first-merger integrals, finite layer composition, equality of direct nucleotide and compiled likelihoods including posterior numerators, posterior identities, scalar enclosure rules, positive quadrature and sequence-contrast recovery under separated arms.

The manuscript applies these identities to MSci by conditioning on a continuous Kingman genealogy. Lean starts with the conditional recurrences. The nucleotide theorem derives the conditional Fourier coordinates from those recurrences. It requires losses to decrease at mergers in finite epochs and to be positive at active root states. The design assumes nonnegative measurable lags, separated arms, fast independent exponential waits and positive survival. Construction of the underlying network process, Python state enumeration, adaptive precision loop and experimental checks lie outside the Lean proofs.

See [credits](docs/CREDITS.md) for attribution.
