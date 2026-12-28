# Sources and checks

The original direction mentions ranked rooted trees and comparing distributions. Samyak and Palacios fully meet that request on isochronous binary ranked shapes. Their peer-reviewed Proposition 3 has the bounding matrices in equation (5). The preprint's corresponding equation was numbered (13). Their Theorem 2 already implies finite moments for linear aggregates through the full coordinate covariance tensor. Their Theorem 3 takes the number of samples to infinity with fixed tree size.

The present manuscript gives a direct linear-time birth-rank formula for the Manhattan balance score, a range-update Euclidean algorithm for any pair of equal-size ranked shapes, and a one-sum finite variance requiring only a linear number of arithmetic operations. Its Gaussian limit and explicit leading variance concern a single growing tree. A title and head-branch search of all open and closed PRs found no earlier package for this ranked-balance question.

The standard-library checker exhaustively generated the ranked shapes with their exact active-lineage Yule multiplicities through twelve leaves. The multiplicities sum to (n−1)! at each size. Brute means, variances and the maximal score agree with the formulas. All explicit triangular F-matrices through nine leaves agree with the one-pass Manhattan computation. The squared Fenwick distances agree with direct matrix subtraction for every pair through seven leaves and 300 seeded pairs each at sizes eight and nine.

Tectonic rendered a two-page PDF. Palomar metadata and static source inspection passed, and the three sets of nine declarations were compared textually. Nine Lean implementation proofs remain unfinished. Lean compilation, kernel audit and comparator execution were deferred.
