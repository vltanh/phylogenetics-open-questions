# What entropy loses in related samples

`ewens1972.3` · [Ewens, Discussion, pp. 104–105](https://doi.org/10.1016/0040-5809(72)90035-4) · [Question](../../../questions/ewens1972.3.json)

The count rows $(3,1)$ and $(1,3)$ have the same entropy. If the same allele is common across related samples, that agreement can carry evidence that individual entropy scores discard. The [draft](../../../answers/packages/ewens1972.3-joint-power/docs/paper.pdf) derives a test from the joint count law and compares it with the best entropy tests of equal size.

## Separating agreement from shared ancestry

Related samples can share a majority allele under neutrality. In the spatial example, after conditioning on skewed rows the neutral probability of agreement can reach $41/50$ even with independent draws given a hidden parent. Using this bound gives a conservative test when the parental distribution is unknown. A specified ancestral law permits a sharper comparison. The independent-locus example instead gains power from combining separate measures of concentration.

[Exact powers and Lean proofs](../../../answers/packages/ewens1972.3-joint-power/README.md) · [Published tests](../../../answers/packages/ewens1972.3-joint-neutrality-tests/README.md) · [Scope](../../../relationships/ewens1972.3--answer--ewens1972.3-joint-power.json)
