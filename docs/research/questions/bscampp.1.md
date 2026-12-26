# Counter offsets in focused EPA-ng placement

EPA-ng v0.3.8 automatically switches to per-rate counters above 2,000 tips. A focused interval starting at site $b$ advances the counter pointer by $b$ instead of $bR$ for $R$ rates. For equal pendant lengths a bound from mismatched sibling pairs excludes the affected synthetic scores by over 1,200 log units. Correcting only this increment restores the singleton edge and score in an exhaustive synthetic example. In paired placements of 150-base fragments held out of the BSCAMPP example, mean delta error is $53/64$ under both builds at 2,000 tips. At 2,001 tips it falls from $162/64$ to $53/64$. At 5,000 tips it falls from $147/64$ to $34/64$.

The paired comparison isolates a cause of increased placement error in a controlled deletion experiment. Attribution of the historical benchmark increase remains open because the original samples, fitted parameters and query batches are distinct.

[Paper](../../../answers/packages/bscampp.1-epa-rate-scaler-focus/docs/paper.pdf) · [Proof map](../../../answers/packages/bscampp.1-epa-rate-scaler-focus/README.md) · [Experiment](../../../answers/packages/bscampp.1-epa-rate-scaler-focus/RESEARCH.md)
