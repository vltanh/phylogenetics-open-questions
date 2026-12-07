# Direct reconstruction from unrooted gene trees

A rooted binary species tree with positive internal lengths and at least five taxa can be estimated directly from complete independent unrooted gene topologies under the multispecies coalescent. The estimator decodes rooted triples from padded quintet frequencies and uses an adaptive insertion search. The locus bound uses the deterministic correct-answer path, even when the quintet queries reuse the same loci.

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex), and [published source scope](RESEARCH.md).
- [Reference estimator](checks/direct_rooted.py), [exact checks](checks/verify.py), and [shared-locus and tie checks](checks/independent.py).
- [Lean scope and replay](docs/FORMALIZATION.md) and [standalone archive](submission/palomar-submission.tar.gz).

Run `python3 checks/direct_rooted.py genes.nwk` from this directory to estimate a rooted topology. The input contains complete binary Newick trees with identical leaf label sets. The default margin depends only on the sample size. Use `--margin` for a specified positive rational margin. The theorem assumes true input topologies. The finite bound is pointwise in the species-tree parameters.
