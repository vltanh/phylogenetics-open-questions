# Local MCMC for the long-indel alignment posterior

The fixed-tree sampler updates an ancestral sequence and its incident marked indel histories. It uses Miklós, Lunter, and Holmes's integrated trajectory weight, with no bound on the size or number of events in the state space. The endpoint proposal has a geometric-count prefix and at most one length adjustment. The acceptance test sums out the ancestral letters by position and compares rational likelihood enclosures against an independent uniform draw.

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex), and [source comparison](docs/SOURCES.md).
- [Reference sampler](checks/sampler.py), [exact checks](checks/verify.py), and [independent synthetic checks](checks/independent.py).
- [Lean scope and replay](docs/FORMALIZATION.md) and [standalone archive](submission/palomar-submission.tar.gz).

Run `python3 checks/verify.py` and `python3 checks/independent.py` from the package directory. The Python interface takes a fixed rooted tree, positive rational branch times, rational indel parameters, and positive rational substitution matrices preserving a common stationary letter law. It updates the augmented state and returns partitions of observed positions into homologous columns. Mixing rates and inference of the phylogeny are outside the result.
