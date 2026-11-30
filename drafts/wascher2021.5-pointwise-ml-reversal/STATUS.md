# Status: Partial

**Question:** `wascher2021.5` — prove that ML species-tree estimation from directly observed gene trees has error no worse than ML from finite multilocus alignments.

## Established result

For two fully specified, strictly positive MSC quartet candidates and the same JC69 channel, the supplied construction gives an arbitrarily strong finite-sample pointwise risk crossing. It handles any prescribed finite positive locus-length vector, includes full coalescence times in the gene observations, and calculates the genealogy risk vector exactly as `(p^m, 0)`.

This resolves the stated fixed-candidate subproblem. It does **not** settle the original comparison when divergence times and population sizes are estimated within each topology, nor fixed-parameter asymptotic error exponents. Parameter values in the construction depend on the prescribed finite sampling design. The catalogue's original question must retain a Partial status for this package.

## Brief closure attempt and reason for stopping

Allowing every ancestral population size and divergence time to vary without lower bounds can make the timed-genealogy likelihood unbounded: shrink an ancestral population interval around one observed coalescent event while sending its population size to zero. This does not provide a new closure. Liu, Yu and Edwards already proved precisely this likelihood singularity in [A maximum pseudo-likelihood approach for estimating species trees under the coalescent model (2010)](https://doi.org/10.1186/1471-2148-10-302), [primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC2976751/).

The known singularity makes a completely unrestricted formulation ill posed; it does not compare the risks of well-defined ML estimators under common population size, compact parameter spaces, or an explicitly specified boundary convention. A genuine answer to the original profiling question must state those conventions and control optimization in both experiments. We stopped this route rather than repackage the known singularity or the fixed-candidate construction as a full solution.

## Verification and formal boundary

The mathematical argument, independent checks and Lean source have been reviewed. There are 48 supplied independent Palomar targets. The proof library and Solution have no admissions or custom axioms; intentional Challenge holes are separate. Lean compilation, kernel checking, runtime axiom inspection, Comparator, NanoDa and actual submission have not been run.

The Lean development proves the explicit analytic calculations and generic measure/decision bridges. The standard graph-to-MSC probability law and tree-pruning interpretation are stated outside the formal construction; final risk assembly has explicit previously derived risk-bound premises. See [docs/FORMAL_SCOPE.md](docs/FORMAL_SCOPE.md).

**Next mathematical target:** a pointwise comparison or counterexample for a precisely specified, well-defined nuisance-profiled MSC likelihood estimator. No such result is claimed here.
