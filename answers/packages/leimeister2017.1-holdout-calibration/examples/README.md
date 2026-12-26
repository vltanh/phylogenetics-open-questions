# Two kinds of example

`left.fasta` and `right.fasta` are short synthetic sequences. The commands in the
main README regenerate `sequence_counts.json` and `sequence_estimate.json` using
the pattern `1111000000??`. There are 169 retained candidates. The raw recovered
match probability is `15/17`, and the selected-fraction estimate is `153/169`.
One inferred pair-law cell is negative (`TA = -2/391`), so the output correctly
reports `physical_probability_law: false`. This is an end-to-end demonstration
of the collector and its diagnostics, not an accuracy benchmark or an iid
experiment. No confidence radius is attached to these overlapping candidates.

`population_counts.json` instead contains integer-scaled exact population
masses for the model with homologous match probability `3/4`, uniform background
match probability `1/4`, and selected homology fraction `1/3`. Its total of 6,912
is only a common-denominator scaling, not a random sample size. Both
`population_estimate.json` (provided background) and
`inferred_population_estimate.json` (shared-margin product-background mode)
recover the exact model values and a valid complete pair law.

The population example permits inference of its background because both latent
classes have uniform letter marginals. This condition is part of the model,
not a guarantee obtained from a finite histogram.
