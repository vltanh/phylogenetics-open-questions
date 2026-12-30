# Hybrid quartet consistency under population-specific mutation rates

[Paper](docs/paper.pdf) · [Formal scope](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

The question `wastral.2` concerns the hybrid weight of [Zhang and Mirarab](https://doi.org/10.1093/molbev/msac215). For a reported quartet, the score is its support multiplied by the exponential of the negative sum of the pendant lengths.

## When does the hybrid keep the correct winner?

For a calibrated reporting class independent of the coalescent and mutation field, a common nonincreasing expected length weight preserves every positive support margin. In particular this covers the original exponential factor under length retention. The rate may vary across populations and time. No bound on its variance is needed.

An early merger on a species cherry forces the species quartet. Coupling the remaining waiting times bounds its total pendant length by the sum on a history without early mergers. The resulting inequality between expected weights transfers the support margin to the hybrid.

On a fixed taxon set, the strong law yields almost sure eventual recovery under the marginal hypotheses and iid loci. The paper gives a joint observation law with one decorated tree per locus, arbitrary exchangeable resets and a quantitative allowance for biased errors.

## Why independence matters

Theorem 13 gives a calibrated quartet model with mean mutation rate one and arbitrarily small variance. Support favors the species quartet. The hybrid favors a rival. Quality and mutation rate are correlated, even though the class is independent of the genealogy.

The full simplex criterion for constant rates, assumptions on observed lengths and exact scope of the strong law appear in the [proof map](docs/FORMALIZATION.md). The [source archive](palomar-source.zip) includes the manuscript and independently executable checks under the [Apache license](LICENSE).
