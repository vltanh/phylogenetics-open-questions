# Verification record

## Mathematical review

Forcey and Scalzo ask for necessary conditions for Kalmanson resistance. The criterion here fixes a circular terminal order and requires the inequalities at every positive conductance assignment. Unit-conductance `K4` satisfies the fixed-weight inequalities even though each terminal order has a crossing linkage. A structural classification for a supplied numerical weighting and order recovery remain open here. [Source question, Section 5.3](https://doi.org/10.3389/fgene.2020.586664)

The review checked the connected completion of disjoint walk supports, the actual spanning two-forest construction, and the signs of the two quartet coefficients. Each competing forest has the same edge count as the selected crossing forest and uses an outside edge. This gives the uniform bound from `1/(2^m+1)` and the strict violation of both inequalities. The finite test family and the pendant cancellation follow from those identities. [Paper and Lean correspondence](docs/coverage.md)

The test suite compares independent linkage search, spanning-forest enumeration and rational grounded-Laplacian inversion. It checks connected graphs on four and five vertices, strict witness inequalities, and the equal-weight `K4` example. The voltage calculation exercises the classical electrical interpretation of the forest quotient. [Exact results](checks/results.json)

## Lean and archive checks

The pinned Lean build and package-wide standard-axiom audit pass. Comparator accepts the matching Solution in Lean, NanoDa and Con-Ron in verified mode. The extracted archive passes the standalone build, axiom audit, definition and statement synchronization, and exact computational checks. The metadata validates against the formalization v0.4 schema.

Lean proves the spanning graph and forest statements using the Kirchhoff quotient as the resistance definition. The manuscript uses the weighted matrix-tree theorem for its electrical interpretation and Shiloach's algorithm for the polynomial recognition bound. The electrical series law supplies the application of the proved pendant cancellation identity. [Palomar coordinates](SUBMISSION.md)
