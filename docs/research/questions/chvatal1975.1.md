# Binary LCS and the four-fifths threshold

`chvatal1975.1` · [Chvátal and Sankoff, p. 315](https://doi.org/10.2307/3212444) · [Question](../../../questions/chvatal1975.1.json)

[Frazier’s preprint](https://hexagonmath.org/pdf/2612.00653v1) gives a computer-assisted affirmative answer using the width 24 [integer certificate](https://doi.org/10.5281/zenodo.24492459). The [draft](../../../answers/packages/chvatal1975.1-lcs-threshold/docs/paper.pdf) obtains an explicit length guarantee. The expected fraction matched exceeds $0.800001$ for every $n\ge335544320$.

At a split of total prefix length $n$, a prefix match and a match on the complementary suffixes concatenate. Their difference has mean zero and moving the split a short distance costs few matches. These facts control the advantage of choosing the split after seeing the letters. The resulting estimate transfers a lower bound for adaptive prefixes to two words of the same fixed length.

[Verification](../../../answers/packages/chvatal1975.1-lcs-threshold/README.md) separates the integer computation from the Lean proofs. A statistical test with an archived sample illustrates a different type of evidence.
