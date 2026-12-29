# Locus-specific introgression in the multispecies coalescent

On a specified finite network with pulse introgression, a locus draws a shared vector of inheritance probabilities. Finite mixtures of products of beta laws and point masses allow dependence across pulses and heterogeneity by genomic stratum. A reference implementation integrates complete DNA blocks, continuous genealogy times and local inheritance effects, and computes posterior model probabilities and local moments. A known-demography design separates power moments up to any prescribed finite degree.

The reference implementation for flouri2020.5 uses contemporaneous samples, one genealogy per locus, conditional independence across loci, finite epochs with pair hazard 2/θ, and a Jukes–Cantor clock. It treats demography and strata as supplied inputs. The information bound concerns arbitrary inheritance laws and the recovery theorem uses explicit lag and survival hypotheses. This standalone implementation compares specified inheritance models. It does not jointly estimate the network and demography or test for selection.

[Paper](../../../answers/packages/flouri2020.5-two-lineage-inheritance/docs/paper.pdf) · [Proof map](../../../answers/packages/flouri2020.5-two-lineage-inheritance/docs/FORMALIZATION.md)
