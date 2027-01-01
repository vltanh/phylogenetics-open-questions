# Census reconstruction in Lean

## Laws and quantifiers

The [Challenge](../lean/palomar/CriticalCensus/Challenge.lean) specifies a stochastic matrix, the replication of each parent, independent draws of child types, iteration by depth, the counts and the test supremum. The [Solution](../lean/palomar/CriticalCensus/Solution.lean) supplies the results from a library independent of the Challenge. All formal probabilities are finite generation laws. An infinite-tree coupling is unnecessary.

The equality of the test distance and half the sum of absolute mass differences holds at every depth. The distance is nonincreasing since permutation of a parent list leaves the law of the next counts unchanged. For a finite state space, convergence to zero uniformly in the roots is equivalent to the absence of a fixed pair with a strictly positive limiting distance. These facts connect the statements to Definition 1.2 of Mossel and Peres.

## Proof dependencies

Forgetting at and below the bound takes only irreducibility, stochasticity, the spectral inequality, an alphabet of size at least two and branching number at least two. The library constructs the stationary vector and a strictly positive power. It derives the stationary average of the block covariances and bounds the final signal by accumulated noise at arbitrary strides.

The internal analytic statements separate the assumptions on a family of finite block laws from their verification for the broadcast process. The proofs supply the common grid, the generating atoms for every relevant height, the cell law and its exact recovery property. Fourier inversion and fourth moments give the weighted error. A Gaussian composition identity, affine cancellation and a sum over cuts imply the normal comparison. No local limit theorem for the channel is an input to the exported results.

The paired formula uses a stationary vector as a parameter. Its existence is proved. The rate theorem constructs one internally. The lower bound designates a fixed pair before quantifying over large depths. The class criterion is parametric in the choice of a closed irreducible class. The existence result provides one on every finite nonempty alphabet.

## Scope and checks

The [proof guide](../CLAIM_MAP.md) links the article to declarations. The [paper routes](paper_routes.tsv) describe mathematical dependencies. The [route comparison](route_differences.tsv) explains the division of lemmas between general bounds and the channel application. The numerical illustration in Example 7, historical identifications and discussion of further questions are outside Lean.

The formal state type is a finite ordinal. The condition on the second eigenvalue means that all spectral values other than one satisfy the bound on the irreducible restriction. The complement matrix has zero rows and columns on the class. The library uses the complex spectrum and real stochastic matrices.

The audit permits only `propext`, `Classical.choice` and `Quot.sound`. Comparator, Nanoda, verified Con-Ron and Lean module replay check the extracted project. Commands and archive checks are in the [package guide](../README.md).
