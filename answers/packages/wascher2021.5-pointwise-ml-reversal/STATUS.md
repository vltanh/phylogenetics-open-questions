# Status: Partial

**Question:** `wascher2021.5` — prove that ML species-tree estimation from directly observed gene trees has error no worse than ML from finite multilocus alignments.

## Established result

For two fully specified, strictly positive MSC quartet candidates and the same JC69 channel, the supplied construction gives an arbitrarily strong finite-sample pointwise risk crossing. It handles any prescribed finite positive locus-length vector, includes full coalescence times in the gene observations, and calculates the genealogy risk vector exactly as `(p^m, 0)`.

The comparison applies to a finite design and two fully specified candidates. Nuisance-profiled likelihood and fixed-parameter asymptotic error exponents require separate analysis.

## Nuisance parameters

Allowing every ancestral population size and divergence time to vary without lower bounds can make the timed-genealogy likelihood unbounded: shrink an ancestral population interval around one observed coalescent event while sending its population size to zero. Liu, Yu and Edwards analyze this singularity in [A maximum pseudo-likelihood approach for estimating species trees under the coalescent model (2010)](https://doi.org/10.1186/1471-2148-10-302), [primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC2976751/).

A risk comparison for profiled likelihood requires a specified parameter space and a decision rule at singular boundaries. Zhu and Yang describe the infinite likelihood and a topology decision rule for their three-species setting. [Zhu and Yang (2021)](https://doi.org/10.1093/molbev/msab009)

## Verification

The Lean build, project axiom audit, and Comparator replay with Lean, NanoDa and verified Con-Ron pass. The manuscript supplies the MSC model interpretation and the alignment-risk bounds used by the final arithmetic. See [the formal scope](docs/FORMAL_SCOPE.md).
