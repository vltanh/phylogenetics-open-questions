# The information cost of locating a mutation

`waterman1976.1` · [Waterman, Smith and Beyer, pp. 380–381](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-014.pdf#page=14) · [Catalogue question](../../../questions/waterman1976.1.json)

A substitution changing `AA` to `BA` occurs immediately. Changing `AA` to `AB` requires copying a letter first. With unit edit prices and a location charge $2+r$ for $r$ preceding matches, the resulting distances are three and four.

## Preserving the best alignment

The [draft](../../../answers/packages/waterman1976.1-location-metric/docs/paper.pdf) proves when the single-pass score is a metric. In the block model a replacement pays for the letters it consumes and produces, plus a single location charge. The waiting law can be a mixture of geometric distributions.

For a supplied finite table with finite costs, take the larger directional cost for each pair. If this separates the sequences, the largest positive triangle deficit, or zero when none is positive, gives the least uniform first-edit fee needed for a metric. The best pass between each pair of distinct sequences is unchanged. A metric based on chains of passes permits a fresh pass through each intermediate word.

[Scope and sources](../../../answers/packages/waterman1976.1-location-metric/docs/sources.md) · [Proofs and checks](../../../answers/packages/waterman1976.1-location-metric/README.md) · [Relationship](../../../relationships/waterman1976.1--answer--waterman1976.1-location-metric.json)
