# Counting doubles on a tree segment

`fitch1970.3` · [Fitch and Markowitz, pp. 588–590, Table III](https://doi.org/10.1007/BF00486096) · [Question](../../../questions/fitch1970.3.json)

A second fixation can overwrite a position that already changed. A variable codon may also cease to be variable after another codon changes. The [draft](../../../answers/packages/fitch1970.3-variable-triplets/docs/paper.pdf) follows a codon’s membership in the active set and the number of its positions differing from the start of the segment. Summing the resulting probabilities gives the expected number of doubles.

## What the double counts determine

When a fixation can trigger a uniform redraw of the active set, short-segment population means identify the active size and the probability of losing variability, given a known pool size and positive persistence with some inactive codons. Allowing different loss probabilities for the codon just hit and its neighbors creates an ambiguity even with means for every true event count.

Table III groups reconstructed changes by length. The calculations in Section 5 show how predictions depend on whether the length is a true event count or a visible distance. The bin bounds and independent-segment examples use stated observation rules. The [published estimates](../../../answers/packages/fitch1970.3-double-fixations/README.md) refer to the fitted models of Fitch and Karon.

[Proofs and checks](../../../answers/packages/fitch1970.3-variable-triplets/README.md) · [Scope](../../../relationships/fitch1970.3--answer--fitch1970.3-variable-triplets.json)
