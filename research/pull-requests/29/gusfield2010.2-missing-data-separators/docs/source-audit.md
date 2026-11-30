# Source and novelty audit

Checked on 2026-11-29. The selected catalogue row was open at the starting
repository revision. This audit distinguishes a literal enumeration obstruction
from the already known general graph phenomenon.

## Original question

- Dan Gusfield, *The Multi-State Perfect Phylogeny Problem with Missing and
  Removable Data: Solutions via Integer-Programming and Chordal Graph Theory*,
  Journal of Computational Biology 17(3), 383–399 (2010),
  [DOI](https://doi.org/10.1089/cmb.2009.0200).
- The catalogue locates the question after Theorem 7 in Section 4.3.1, p. 394.
- The accessible [author's conference version](https://csiflabs.cs.ucdavis.edu/~gusfield/recomb09galleys.pdf),
  RECOMB 2009, pp. 294–310, states the same extension question after Theorem 5,
  p. 305. Its definitions of the partial matrix and partition-intersection graph
  are used literally. Its parameter `k` is the number of permitted states;
  this package fixes `k=2`.
- The size restriction is material: the theorem enumerates relevant legal
  minimal separators of size less than `m`. Our `q+r` separators satisfy it.
- The journal PDF endpoint could not be retrieved in this environment; the
  source statement was verified against the accessible conference text and the
  journal citation was verified through the author's publication list and
  PubMed. No additional unseen journal claim is relied on.

## Prior graph construction

Anne Berry, Romain Pogorelcnik and Geneviève Simonet,
*An Introduction to Clique Minimal Separator Decomposition*, Algorithms
3(2), 197–215 (2010), [DOI](https://doi.org/10.3390/a3020197), Figure 3,
explicitly gives the Cartesian product of choices along parallel paths as an
exponential family of minimal separators. This is the unpadded graph core
used here, and is credited throughout.

Rob Gysel, [*Potential Maximal Clique Algorithms for Perfect Phylogeny
Problems*](https://arxiv.org/abs/1303.3931), arXiv:1303.3931 (2013), introduction,
notes that the number of minimal separators is exponential in general while
studying algorithms polynomial in that number. The published version is
*Minimal Triangulation Algorithms for Perfect Phylogeny Problems*, LATA 2014,
LNCS 8370, 421–432.

Tuukka Korhonen and Matti Järvisalo,
[*Finding Most Compatible Phylogenetic Trees over Multi-State Characters*](https://tuukkakorhonen.com/papers/kj.aaai20.pdf)
(AAAI 2020), studies improved algorithms for general character data and
describes preprocessing. Our theorem does not claim to defeat such
preprocessing or to make recognition difficult on the constructed family.

## What this package establishes

The explicit partial binary matrix gives a source-model realization of the
classical separator product. Filling the missing entries yields an explicit
one-change parent tree. Dense marker padding preserves exactly `2^q` minimal
separators of the chosen pair while making every row and column arbitrarily
complete, with both matrix dimensions linear in `q` at each fixed tolerance.

The source's literal all-separator enumeration extension therefore has a
negative answer. The narrower claim of novelty is the fully specified matrix
family, its compatibility certificate, and its density refinement. The search
did not locate this exact strengthened construction; absence from these
searches is not a proof of originality. Publication-level novelty review is
still needed.

No claim is made against implicit separator descriptions, output-sensitive
enumeration, arbitrary small ILP formulations, or specialized decision
algorithms. Other questions from the paper, including the probabilistic
explanation of empirical efficiency, remain outside this package.
