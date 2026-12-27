# Scope and checks

The [statistical framework](paper.pdf) uses the event that every observed pair distance is within $\epsilon$ of its population value. Its familywise guarantee is unconditional with respect to selection. The population order need not be unique. A positive score in a general distance array certifies an opposition contrast. Its interpretation as average length across input trees uses a common circular order and a mixture of distances. Graphs with the same distances can have different generating histories.

The [executable tests](../code/check.py) compare the signed inverse with individual cut columns and random signed reconstructions. An exhaustive pair search checks the strongest-crossing routine. Perturbations at the endpoints and center of a common error interval check quartet decisions, including arbitrary orders on an additive quartet. Larger seeded cases check the power bound on circular distances and null behavior on permuted tree distances.

Named scores are tested for invariance, recovery from circular distances, exclusion of noninterval splits, stability, and conflict on transversal quartets. Tests cover a common-order mixture, the incompatible mixture equal to a star, a triangle violation with no quartet violation and a shortest-path metric on $K_{2,3}$ that passes the triangles but has no compatible order.

For small arrays an independent reference enumerates candidate active faces, solves the normal equations by rational elimination and checks feasibility and reduced costs. It tests the fitted bands and dual gap on exact and perturbed trials. An additive path with pendants has an exact wrong-order fit with positive crossing weights. Its loss is $2328$, its optimization gap is zero and both named scores vanish.

## Arithmetic

The implementation converts finite inputs to Python `Fraction` values. A floating-point input denotes its stored binary value. Use rational input for exact intended decimals. A displayed weight omitted from the graph has value zero for that trial. The dual is constructed and checked against every column. Negative trial weights and infeasible supplied duals are rejected.

Square roots use upward rounding on a rational grid by integer square root and a remainder check. For the bounded-data radius write $x=2^k y$ with $1\le y<2$. For $1\le u\le2$ and $t=(u-1)/(u+1)$ evaluate the positive series for $\log u$ through $t^{63}$. The remainder is at most $2t^{65}/(65(1-t^2))$ by geometric summation. Combine the upper bounds for $\log 2$ and $\log y$. Tests compare the implemented radius with high-precision decimal evaluations. The Lean theorems use exact real radii. The outward rounding in the implementation makes the bands conservative.

See [verification commands](../VERIFICATION.md) and [the proof map](FORMALIZATION.md). The implementation and operation counts are separate from the formal mathematical claims.
