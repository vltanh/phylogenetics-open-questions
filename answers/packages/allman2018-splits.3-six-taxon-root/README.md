# Rooting the three-cherry species tree from split probabilities

[Paper](docs/paper.pdf) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md) · [Source archive](palomar-source.zip)

Linear scores of split probabilities identify the root-adjacent cherry for every positive finite resolving length in the six-taxon three-cherry case. Pooling over within-cherry exchanges gives a sharp contrast bound of 3/2 and a finite error guarantee for independent gene trees. Together with the published generic reduction this gives generic rooted identification from five taxa onward. Quartet rootings can agree on every split probability.

The six-taxon calculation assumes the three cherries are known, one sampled lineage per taxon, finite nonnegative cherry stems and a positive finite resolving edge in the multispecies coalescent. The sample bound assumes independent, identically distributed true gene trees. The all-taxon conclusion is generic for rooted binary species trees and invokes Allman, Degnan and Rhodes, Theorem 3 and Corollary 4.

## Using the test

Run `python3 -B checks/infer_root.py checks/example.json --epsilon 1/1000` for the exact linear scores. The optional error bound applies simultaneously to the named split frequencies.

For the pooled test run `python3 -B checks/infer_pooled.py trees.json --alpha 1/20`. Each element of the JSON array represents a binary gene tree by the sides of its nontrivial splits. Either side of a split may be used.

```json
[["ac", "de", "abc"], ["ab", "cd", "ef"], ["ce", "df", "ace"]]
```

The script distinguishes the observed winner from a certified topology. The probability of declaring a wrong root is bounded by the requested error level under the stated sampling assumptions. No declaration is made on a tie or an insufficient margin.
