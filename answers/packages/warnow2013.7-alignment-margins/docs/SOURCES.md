# Source guide

[Warnow, 2013](https://doi.org/10.1007/978-1-4471-5298-9_6), *Large-Scale Multiple Sequence Alignment and Phylogeny Estimation*, §6.5.1, p. 125, discusses the limits of sum-of-pairs and total-column scores as predictors of tree accuracy. [Nelesen et al., 2008](https://psb.stanford.edu/psb-online/proceedings/psb08/nelesen.pdf), §4, p. 35, ask for alternative metrics after studying guide trees, progressive alignments and downstream phylogeny estimation. These observations motivate [the catalogue question](../../../../questions/warnow2013.7.json).

The [alignment score and topology manuscript](../../warnow2017.6-alignment-score-topology/docs/paper.pdf) studies deterministic parsimony and likelihood examples. Theorem 2 here concerns the same growing random sample under a uniform equal-input model, with equal counts for each taxon pair and different limiting distance trees. Theorem 5 uses the proposed downstream splits and a reference alignment. It does not rank aligners from an alignment score alone.

[Atteson, 1999](https://doi.org/10.1007/PL00008277), Theorem 4, p. 275, supplies the neighbor-joining safety radius used in the paper. For a fixed positive-length binary tree, uniform distance error strictly below half the shortest edge suffices for exact topology recovery. In Theorem 2 the taxon set is finite and the limiting trees are fixed. Pointwise convergence thus yields each required uniform bound eventually. The Lean proofs end at convergence of corrected distances for this application.

The [bibliography](paper.tex) gives related work on bias, confidence and alignment distances. Empirical claims in the source studies concern their own pipelines. The algebraic checks in this package do not replicate those experiments.
