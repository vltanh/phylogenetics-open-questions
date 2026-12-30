# Source and prior-work audit

## The exact challenge

In §8.4.3, p. 172 of *Reconstructing Optimal Phylogenetic Trees*, Bernard
M. E. Moret and Tandy Warnow describe the limit of scaling GRAPPA when it
still generates every tree. After reporting the improvement from ten to
sixteen leaves, they ask for a different search that will reach twenty
or more genomes. The older model under discussion in §8.4 is the
minimum total breakpoint score, with internal orders also optimized.
[Author's copy, p. 172](https://www.cs.unm.edu/~moret/dagstuhl1.pdf#page=10)
[Published chapter](https://doi.org/10.1007/3-540-36383-1_8)

## Published comparisons

- Moret, Tang, Wang and Warnow's §5.4 describes layered search and
  explicitly generates every topology in its second phase. §5.5 gives
  the different, time-limited experiment used for twenty or more
  genomes. §7 proposes branch-and-bound as a possible use of their
  lower bounds. They also use corrected distances in some optimization
  and experiments. The exact breakpoint search here works on genome
  states and optimizes the original distance.
  [Moret et al., 2002](https://www.cs.unm.edu/~moret/jcss.pdf#page=15)
- Tang and Moret's DCM-GRAPPA scales to many more leaves. Its output
  combines trees optimized on subsets, so the result does not establish
  global exactness for this breakpoint objective.
  [Tang and Moret, 2003](https://doi.org/10.1093/bioinformatics/btg1042)
- Bryant defines the normalized signed circular distance in §2.1 and
  proves median hardness in §3. His 2004 paper defines a problem on a
  specified phylogeny at p. 235. In §5, p. 247 onward, it bounds the
  assignment score of that tree. The search here changes topology and
  uses a different restriction, based on excess over a terminal-state
  tree lower bound.
  [Bryant's median manuscript](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2020winter/cg/b1998.pdf)
  [Bryant, 2004](https://doi.org/10.1016/S1570-8667(03)00077-7)
- Gramm and Niedermeier give an exact median algorithm with a bound on
  its score, and use it in a heuristic for phylogeny search. We use a
  parameter computed from distances on all observed orders and retain
  optimality over all topologies.
  [Gramm and Niedermeier, 2002](https://doi.org/10.1093/bioinformatics/18.suppl_2.S128)
- Dreyfus and Wagner's Algorithm A gives exact Steiner optimization in
  a finite weighted graph. The proof here restricts the implicit graph
  of circular genomes, relates it to binary phylogeny, and bounds the
  number of terminal groups.
  [Dreyfus and Wagner, 1971](https://doi.org/10.1002/net.3230010302)

## Repository comparisons

The catalogue and open and closed pull requests were searched for
`moret2002-challenge.7`, `moret2002-challenge`,
`"breakpoint phylogeny"`, `"breakpoint" "Steiner"`,
`"Dreyfus" "genome"`, `"common adjacencies"` and `"GRAPPA"`.
The merged unequal-content extension in #1104 addresses a different
data model. Other nearby drafts cover fixed medians, score-parameterized
multi-chromosomal DCJ, tighter lower bounds, or the guarded block
restriction. None of those records gives the excess certificate and
candidate search here.

- [#723, average-distance breakpoint median](https://github.com/vltanh/phylogenetics-open-questions/pull/723)
- [#1104, published GRAPPA extension](https://github.com/vltanh/phylogenetics-open-questions/pull/1104)
- [#1629, published tree score bounds](https://github.com/vltanh/phylogenetics-open-questions/pull/1629)
- [#1632, score-parameterized DCJ decomposition](https://github.com/vltanh/phylogenetics-open-questions/pull/1632)
- [#1704, exact parsimony for guarded layouts](https://github.com/vltanh/phylogenetics-open-questions/pull/1704)

The new result uses the equal-content circular model with unique markers.
Its runtime is controlled by an observed parameter. The computational
examples are synthetic signed marker orders.
