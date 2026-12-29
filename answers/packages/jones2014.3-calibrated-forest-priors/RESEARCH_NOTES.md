# Literature on expert priors

1. Jones (2014), *Species delimitation and phylogeny estimation under the
   multispecies coalescent*, [doi:10.1101/010199](https://doi.org/10.1101/010199).
   The discussion asks how a prior on clusterings can express taxonomic expertise.
2. Jones (2017), *Algorithmic improvements to species delimitation and phylogeny
   estimation under the multispecies coalescent*,
   [doi:10.1007/s00285-016-1034-0](https://doi.org/10.1007/s00285-016-1034-0).
3. Jones (2015/2016), *Specifying expert priors for species delimitation*,
   [author-hosted note](https://indriid.com/2016/2016-04-18-priors-pairs.pdf).
   It supplies an existing spanning-tree-product construction and
   acknowledges changed pairwise marginals. The present correction addresses
   exact calibration on a fixed forest.
4. Galvin and Thanh (2013), *Stirling numbers of forests and cycles*,
   [doi:10.37236/3170](https://doi.org/10.37236/3170), especially the forest counts.
   These counting identities are credited prior results.
5. Sukumaran, Holder and Knowles (2021), *Incorporating the speciation process
   into species delimitation*,
   [primary article](https://pmc.ncbi.nlm.nih.gov/articles/PMC8118268/).
   DELINEATE incorporates known species identities and a speciation process. This
   differs from exactly matching arbitrary soft probabilities on an elicitation
   forest. No claim is made to replace its biological model.

The graph criterion covers cyclic elicitation, with costs that grow with the largest bag. The result leaves the choice of informative probabilities from morphology and location, efficient dense inference and integration with STACEY open.
