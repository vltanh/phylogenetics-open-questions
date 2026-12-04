# Source and prior-work checks

## Original question

`warnow2005.8` comes from §1.8, p. 1-21 of Tandy Warnow's *Disk Covering
Methods*. The chapter describes the number of taxa and large underlying
edge lengths as separate obstacles to direct exact GRAPPA optimization.
It credits the recursive disk covering work with addressing the first.
The graph search here is over all labelled binary trees. The paper's two
hardness promises concern, respectively, observed breakpoint distances
and inversion lengths in every optimal reconstruction.
[Author's copy](https://www.cs.utexas.edu/~tandy/dcm-chapter.pdf#page=21)

## Published results and their scope

- Bryant's §§2.1 and 3 define the signed circular distance and give
  NP-hardness of the three-genome median. The present reduction instead
  preserves the best-topology set for an arbitrary number of taxa and
  imposes an explicit near-maximum pairwise distance promise.
  [Bryant manuscript](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2020winter/cg/b1998.pdf)
- Caprara treats the exact three-genome reversal median. The forced
  labelled graft here is a restriction on branch lengths of every global
  optimum, with a variable number of leaves.
  [Caprara, 2003](https://doi.org/10.1287/ijoc.15.1.93.15155)
- Kováč's Theorem 5 and end of §5.1 give breakpoint quartet parsimony
  hardness for the multichromosomal model, and large parsimony hardness
  from that construction. His reductions use a four-taxon construction
  whose optimum topology can be specified in advance. Our promise holds
  on a single chromosome and the reduction preserves arbitrary
  optimal-topology instances.
  [Kováč, 2014](https://doi.org/10.1089/cmb.2013.0004)
- Gramm and Niedermeier's exact algorithm bounds a three-order median by
  its breakpoint score. Their tree construction is heuristic. Moret and
  coauthors' corrected pairwise distances target underlying event counts.
  Neither gives an exact search for unbounded breakpoint distances on all
  topologies in the model here.
  [Gramm and Niedermeier, 2002](https://doi.org/10.1093/bioinformatics/18.suppl_2.S128)
  [Moret et al., 2001](https://doi.org/10.1137/S0097539701397229)
- Graham and Foulds's Theorem 4.5 supplies hardness of hypercube Steiner.
  Misra and coauthors' §§2.2–2.4 and main theorem in §3 justify Buneman
  pruning for weighted binary data. Dress and coauthors' Theorem 5.1
  specifies blocks and gates, giving the decomposition used after the
  guarded genome reduction.
  [Graham and Foulds, 1982](https://mathweb.ucsd.edu/~ronspubs/82_10_phylogenies.pdf)
  [Misra et al., 2010](https://www.cs.cmu.edu/~blelloch/papers/MBRS10.pdf)
  [Dress et al., 2011](https://arxiv.org/abs/1101.4927)

## Repository search

The catalogue, answer records and open and closed PRs were searched for
`warnow2005.8`, `"very long" "rearrangement"`, `"breakpoint" "inversion"`,
`"inversion" "saturation"`, `"gene order" "long branches"`,
`"ancestral genome" "breakpoint"`, `"Breakpoint medians"`,
`Buneman parsimony` and `grappa`. No earlier record gave the two distance
promises or a split-component algorithm for this question. Relevant
records restrict the median or topology, bound the total DCJ score, give
distance calibration, or analyze a disk-cover schedule.

- [#1683](https://github.com/vltanh/phylogenetics-open-questions/pull/1683)
  proves a fixed-topology guarded inversion/DCJ theorem and gives
  the orientation feature bound used here.
- [#1632](https://github.com/vltanh/phylogenetics-open-questions/pull/1632)
  gives a multi-chromosomal DCJ algorithm with a total-score parameter.
- [#1256](https://github.com/vltanh/phylogenetics-open-questions/pull/1256)
  studies inversion medians with bounded common blocks.
- [#723](https://github.com/vltanh/phylogenetics-open-questions/pull/723)
  parameterizes a signed breakpoint median by average distance.
- [#1667](https://github.com/vltanh/phylogenetics-open-questions/pull/1667)
  studies safe thresholds for recursive disk covering.
- [#1104](https://github.com/vltanh/phylogenetics-open-questions/pull/1104)
  records the published unequal-content GRAPPA extension.

The partial scope concerns the biological equal-content signed-order
models. No random evolutionary process is assumed. The algorithms cover
guarded inputs and the specified breakpoint padding. An exact search
algorithm for arbitrary long-edge gene orders remains outside this result.
