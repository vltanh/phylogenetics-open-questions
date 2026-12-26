# Source guide

[Linder and Warnow](https://doi.org/10.1201/9781420036275.pt5) discuss unequal probabilities among events of the same kind. Their [author manuscript](https://www.cs.rice.edu/~nakhleh/COMP571/Fall05/Phylogenetics/LinderWarnowTutorial.pdf#page=32) gives short and long inversions as an example in Section 1.6, page 1-32. They cite [Swenson, Marron, Earnest-DeYoung and Moret](https://www.cs.unm.edu/~moret/alenex05.pdf) for work on approximating the realized number of events between endpoints.

## Weighted edits

[Pinter and Skiena](https://doi.org/10.11234/gi1990.13.103) study sorting by reversals with additive costs depending on length. [Terauds and Sumner](https://doi.org/10.1007/s00285-022-01744-0) develop algebraic likelihoods for weighted permutation models. The [signed inversion model](paper.pdf) assigns a negative log probability to each permitted mark, including its start. This gives a minimum cost on reachable orders. A most probable marked sequence at a fixed count solves a different problem from a maximum likelihood comparison of endpoints, which sums over compatible histories and mixes over counts.

Theorem 5 studies the edit minimum as a distance estimator. It bounds the expected error by counting isolated starts, then proves convergence after rescaling in a regime where the expected count grows and the count per start tends to zero. A positive nonuniform length distribution supplies genuine negative log probabilities for this regime. The result concerns the optimal value and does not bound the computational cost of obtaining it.

## Evolutionary distances

[Wang and Warnow](https://doi.org/10.1137/S0097539701397229) study inference from expected breakpoint distances. Section 6 uses exact and approximate expected breakpoint distances to infer event counts. Section 8, page 129, discusses extending Approx-IEBP to classes of events that are equiprobable within each class. It gives inversions grouped by length as an example.

The signed position moments depend on the unknown class exposures through a finite cosine expansion. Its coefficients recover the expected count per start of every length on a path. The model permits different length profiles on different edges. Realized counts require an additional sampling error term. Pairwise total exposures are additive on the unrooted tree. [Atteson's radius theorem](https://doi.org/10.1007/PL00008277) supplies the cited neighbor-joining guarantee.

The [verification guide](REPORT.md) distinguishes exact expectations in fixed coordinates from estimates based on a single pair of observed circular orders. Unknown positional preferences within a length, changing label sets and other events require different models.
