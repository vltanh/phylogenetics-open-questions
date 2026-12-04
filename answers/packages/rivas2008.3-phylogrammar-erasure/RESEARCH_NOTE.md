# Research note for rivas2008.3

## Source and exact scope

Rivas and Eddy, Discussion p. 18, propose adding insertion and deletion
events to phylo-HMMs and phylo-SCFGs without changing algorithmic complexity
and with insertion and deletion parameters inferred from data. Their
equations (12) and (15) give the conditional and joint ordered pairwise
law. Equations (20)–(27) give the single-origin tree peeling weights,
and equations (28)–(29) discuss hidden all-gap columns.
[Primary paper](https://doi.org/10.1371/journal.pcbi.1000172)

The new grammar uses normalized tree emissions with one origin per
column. A one-edge right-linear specialization reproduces the native
ordered pairwise law. Paired rules may keep both, one, or neither of
their emitted columns. On branching trees the grammar uses the stated
stochastic emission law and explicitly projects sampled sequences,
including all erased events. The exact inside and E-step algorithms
retain the fixed-grammar input-length exponents. Their constants still
depend on the number of track masks and the tree and grammar sizes.
Parameters learned in the demonstration are independent endpoint
probabilities. Tied branch-time rate models and empirical fitting
remain separate.

## Prior work

All-state exact searches for rivas2008.3, eQRNA, and Rivas with
phylo-SCFG found no direct repository package. The scalar correction
in #256 is a separate answer to rivas2008.2. The dependent-column
package #1766 for rivas2008.1 uses a Markov chain of insertion and
deletion modes. Here dependence comes from grammar derivations,
and learning counts events that yield no observed terminals.
[Scalar correction #256](https://github.com/vltanh/phylogenetics-open-questions/pull/256) ·
[Dependent columns #1766](https://github.com/vltanh/phylogenetics-open-questions/pull/1766)

- Rivas (2005), the source's reference 46, gives gap-extended
  residue emissions and time-dependent affine transition rules in
  pair/profile models, including an eQRNA application discussed in
  the Conclusion. The RNA SCFG component there has fixed state transitions.
  Its probabilistic gap transition allows gap residues to revert in
  the augmented model. It does not derive the sampled-tree invisible
  terminal closure of the 2008 unique-origin model.
  [Rivas 2005](https://doi.org/10.1186/1471-2105-6-63)
- Klosterman et al. (2006), Algorithm, describe stochastic
  phylo-grammars and phylo-EM based on substitution emissions.
  Bradley and Holmes (2009), Methods, compose branch grammar
  transducers and reconstruct structured sequence histories. These
  are related exact inference methods for different generative laws.
  [XRate](https://doi.org/10.1186/1471-2105-7-428) ·
  [Evolutionary Triplet Models](https://doi.org/10.1371/journal.pcbi.1000483)
- Stolcke, §4.7, computes nullable probabilities and eliminates
  empty productions for ordinary probabilistic grammars. This
  machinery explains the matrix closure. The additional result
  here connects it to normalized single-origin phylogenetic emissions,
  multitrack or fixed-alignment projection, and posterior counts of
  erased insertions and deletions.
  [Stolcke 1995](https://aclanthology.org/J95-2002/)
