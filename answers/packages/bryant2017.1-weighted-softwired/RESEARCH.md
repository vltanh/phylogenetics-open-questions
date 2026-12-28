# Source conventions

[Christopher Bryant, Mareike Fischer, Simone Linz and Charles Semple](https://doi.org/10.1016/j.jtbi.2017.01.013), *On the quirks of maximum parsimony and likelihood on phylogenetic networks*, Journal of Theoretical Biology 417 (2017), 100–108. See the [author manuscript](https://simonelinz.wordpress.com/wp-content/uploads/2017/01/bfls172.pdf) and the following locations in the journal version.

* Section 4.1 maximizes over embeddings of each displayed tree, then takes the largest weighted tree likelihood. The distribution may depend on the site. A site has one substitution assignment on the network. The profiled criterion can choose that assignment jointly with the maximizing label. The maximum can therefore be attained one label at a time.
* In the example around Fig. 5 the binary character costs one or two changes and the weights are $1/4,3/4$. The profile $3/32$ beats $1/16$. This compares displays within a network. The quartet in the accompanying paper compares the network with a tree as a separate competitor.
* Section 5 on page 108 asks about scaling in the presence of nonuniform probabilities. The additive penalty answers the score-adjustment interpretation. A literal multiplier fails universally. A weight common to all alternatives cancels in comparisons. Normalizing the uniform distribution separately for each network need not produce that common weight.

[Tuffley and Steel, Theorem 5](https://doi.org/10.1007/BF02459467) gives the classical tree profile under the symmetric model and independent site mechanisms. The endpoint construction here works with subdivisions in a single arc space. In fidelity coordinates, a zero fidelity gives a fresh uniform letter and fidelity one copies the parent.

[Lutteropp et al., NetRAX, Section 2.1](https://doi.org/10.1093/bioinformatics/btac396) discusses probabilities and duplicate displays. The pushforward in this package sums masses over all switchings of the same tree. The multiplicity inequality compares the resulting maximum with a maximum over individual switchings.

The fitted shared distribution is a separate optimization over the full probability simplex. A common edge mechanism, a mixture likelihood summed over trees, or a parametrized subset of distributions induced by a network requires a separate argument.
