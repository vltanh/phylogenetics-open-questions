# Biallelic marker likelihoods under continuous migration

A joint count recursion computes the finite-sites likelihood of unlinked biallelic markers under piecewise constant continuous migration, independent admixture pulses and population joins. The ancestral epoch may retain migration. A drift test and Poisson bounds give rational intervals of arbitrarily small width for rational parameters. The count law is normalized and yields likelihoods for variable sites and posterior bounds for a finite set of models.

The neutral structured coalescent has a finite set of populations, finite samples, asymmetric recurrent mutation and piecewise constant rates. In the final constant epoch every population must have a migration path, possibly empty, to positive total mutation. Samples are exchangeable within each population. The joint table can be expensive for large samples from many populations. The result is a likelihood algorithm with a reference implementation, independent of BEAST.

[Paper](../../../answers/packages/snapp.6-continuous-migration/docs/paper.pdf) · [Proof map](../../../answers/packages/snapp.6-continuous-migration/docs/FORMALIZATION.md)
