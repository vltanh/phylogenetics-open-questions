# Research status: Partial

## Original catalogue question

`metal.1` asks:

> Generalize the data-requirement analysis of METAL (Theorem 4) to the case where the mutation rate of each population/branch is allowed to change across gene trees, rather than being constant across them.

Source: Dasarathy, Nowak and Roch, *Data Requirement for Phylogenetic Inference from Multiple Loci: A New Distance Method* (2015), Section 3, after Theorem 4, p. 426, [doi:10.1109/TCBB.2014.2361685](https://doi.org/10.1109/TCBB.2014.2361685).

## Established result

The requested data-requirement guarantee is established for **finite population-specific rate laws drawn independently across populations and loci**, with the same laws at every locus and rates independent of the genealogy. Population sizes may differ; a molecular clock is unnecessary. Each drawn rate is shared by all lineages in that population at that locus.

The package proves exact additive distances, a complete internal-edge collapse criterion, explicit reconstruction margins and weighted-locus concentration. With fixed positive rate envelopes and bounded tree diameter, `O(f⁻² log(n/δ))` independent loci suffice. Loci may have unequal lengths and arbitrarily dependent sites. A fixed-GTR structural extension is also given.

## What remains

This is **Partial**, because independence is a substantive restriction on the original question. A universal guarantee over arbitrary correlated nonclock rate mixtures is already impossible: Allman, Long and Rhodes (2019) supply a counterexample, credited in the paper. The useful unresolved direction is to identify broader correlated classes with quantitative guarantees, rather than assert that unrestricted METAL consistency can hold.

Continuous rate laws, random time profiles within populations, differing rate laws across loci, changing substitution matrices and genealogy-dependent rate environments are not covered by this formal package. No unproved approximation argument is used to claim those cases.

The Lean library and independent Solution contain source-reviewed complete proof drafts without admissions or custom axioms. Compilation, kernel/axiom auditing, Comparator/NanoDa and external Palomar submission remain unperformed. [The proof map](docs/PROOF_MAP.md) states the external-background boundary.

## Decision

Keep this substantial independent-rate result marked Partial and move to a new question. No general correlated-rate theorem is currently justified; adding routine lemmas would not settle that missing scope.
