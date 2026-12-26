# When does matching the haplotype count suffice?

`ewens1972.5` · [Ewens, Discussion, p. 105](https://doi.org/10.1016/0040-5809(72)90035-4) · [Question](../../../questions/ewens1972.5.json)

In a sample of four copies with two haplotypes, the balanced outcome $(2,2)$ has probability $3/11$ under the Ewens law. With a neutral bottleneck followed by recombination and mutation, that probability can move in either direction. The [draft](../../../answers/packages/ewens1972.5-conditional-calibration/docs/paper.pdf) derives the largest probability over an explicit range of rates and bottleneck sizes. It uses the bound to calibrate a high entropy test.

## What to specify

The conditional distribution depends on the founding population, transmission model, size history and sampling scheme. With known parameters one can enumerate counts or simulate until the desired number of matching samples is reached. With uncertain parameters the draft gives bounds for a grid of models and proves when equal rejection probability throughout the family would force a count test to be constant. Controlling rejection from above still permits an informative test.

[Proofs and exact computations](../../../answers/packages/ewens1972.5-conditional-calibration/README.md) · [Published models](../../../answers/packages/ewens1972.5-linked-changing-size/README.md) · [Scope](../../../relationships/ewens1972.5--answer--ewens1972.5-conditional-calibration.json)
