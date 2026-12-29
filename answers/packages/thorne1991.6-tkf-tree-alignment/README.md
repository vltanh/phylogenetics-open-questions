# Multiple alignment under TKF91 on a given tree

The 1991 paper introduces a likelihood for a pair of sequences. Its last paragraph asks for a way to find and represent multiple alignments, mentioning sequence graphs as a possible representation. It imposes no polynomial running-time condition in the number of taxa. [Thorne, Kishino and Felsenstein, p. 124](https://pages.stat.wisc.edu/~larget/phylogeny/Thorne-Kishino-Felsenstein-JME-1991.pdf#page=11)

Lunter, Miklós, Song and Hein specify TKF91 on a tree, with single-letter insertions and deletions and an equilibrium root sequence. Appendix C constructs a weighted graph whose complete paths have the probabilities of the corresponding evolutionary histories. Lemma 3 supplies the unique event ordering for each history. With the observed leaf strings fixed, Viterbi traceback through the full graph gives a maximizing history. Recording the leaf letters in the emitted homology columns gives a gapped multiple alignment. Section 5 and Table 2 carry this out on four globins. Hein, Jensen and Pedersen also give a four-sequence example in Table 2 of their recursion paper. [Lunter et al., pp. 875–876, 887–888](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-alignment/lunter2003/paper.pdf#page=7) · [Hein, Jensen and Pedersen](https://doi.org/10.1073/pnas.2036252100)

Lunter et al. explain on p. 872 that leaf homology forgets events at internal nodes. Several histories can induce the same leaf alignment, so maximizing the probability of a history and summing the probabilities of all histories inducing one homology relation give distinct objectives. The fast one-state sum on pp. 873–874 evaluates an observed-data likelihood. Viterbi uses the full graph. These distinctions matter when reproducing Table 2. [Lunter et al., §§2, 4 and Appendix C](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-alignment/lunter2003/paper.pdf#page=4)

The catalogue package for [PR 158](https://github.com/vltanh/phylogenetics-open-questions/pull/158) concerns alternating maximization for a *pair*. [PR 421](https://github.com/vltanh/phylogenetics-open-questions/pull/421) profiles indel parameters. Neither supplies the multiple-sequence result.

## Attribution

Gerton Lunter, István Miklós, Yun S. Song and Jotun Hein developed the algorithm. OpenAI Codex compared its objective and output with the question in the Formal Phylogenetics catalogue.
