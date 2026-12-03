# Joint inference for species trees and finite linked genealogies

Question `ane2007.7` asks for joint coalescent inference of a gene-to-tree map and a species tree with more realistic genetic linkage. A finite ancestral-material process supplies a joint likelihood and posterior over a menu of dated species trees and rooted gene-to-tree maps. The model assumes a single genealogy within each known locus, recombination between loci, and conditionally independent binary symmetric columns. The computation integrates the continuous coalescence times. The state and Fourier sums can be large.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Primary-source audit](docs/SOURCES.md)
- [Lean statement map and unfinished work](docs/FORMALIZATION.md)
- [Synthetic linked-trio checks](checks/verify.py), using Python 3.10+ and the standard library
- [Standalone Palomar source](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

Run `python -B checks/verify.py` from this directory. The numerical check uses floating-point arithmetic. The paper proves truncation bounds for interval evaluation. The Lean and Comparator runs were deferred.
