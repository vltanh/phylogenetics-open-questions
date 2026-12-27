## Partial answer to `durand2011.1`

The exact contrast and conditional count law assume deterministic viability selection with common initial sister frequencies and independent loci. Linkage, drift and selected genealogies remain open.

A positive diploid fitness triple gives a spectrum-independent population contrast exactly when the square of heterozygote fitness equals the product of homozygote fitnesses. With independent loci, conditioning on an informative pattern changes the weighting. For fitnesses `(1,2,1)`, initial frequencies `1/10` and `7/10` and common third-population frequency `9/10`, the population contrast is `13/4695` while the mean observed ratio conditional on a positive denominator is `−1181/162285`.

AI review checked the spectrum endpoints, the count recursion, the conditioning event and the interior sign reversal by exact enumeration. Lean verified the library and Solution with only standard axioms.
