# Primary sources and status audit

Checked on 2026-11-29 (America/Chicago).

1. G. E. Blelloch, K. Dhamdhere, E. Halperin, R. Ravi, R. Schwartz and S. Sridhar,
   *Fixed Parameter Tractability of Binary Near-Perfect Phylogenetic Tree
   Reconstruction*, ICALP 2006, LNCS 4051, 667–678.
   DOI: https://doi.org/10.1007/11786986_58
   Author-hosted full text: https://www.cs.cmu.edu/~guyb/papers/BDHRSS06.pdf
   Section 3.3, Lemma 8, establishes the 72^q bound after charging Step 2c
   guesses against reduced residual penalty. Section 4, p. 677, identifies the
   analogous Step 2a trade-off for the expanded version. This is the exact source
   of catalogue question `blelloch2006.2`.

2. S. Sridhar, K. Dhamdhere, G. E. Blelloch, E. Halperin, R. Ravi and R. Schwartz,
   *Algorithms for Efficient Near-Perfect Phylogenetic Tree Reconstruction in
   Theory and Practice*, IEEE/ACM TCBB 4(4), 561–571, 2007.
   DOI: https://doi.org/10.1109/TCBB.2007.1070
   Author-hosted full text: https://www.contrib.andrew.cmu.edu/~ravi/tcbb07.pdf
   Bibliographic record: https://pubmed.ncbi.nlm.nih.gov/17975268/
   Section 4.4, Lemma 4.10 (pp. 568–569), delivers the promised trade-off.
   Its displayed recurrence is the starting point of this package. The proof
   uses 18^(beta+1)(19/17)^(alpha+1), giving base 342/17 < 20.12,
   and states the simpler 21^q bound. The published phylogeny and Steiner
   arguments remain external background here.

3. L. Meng, D. Salvador Novo, A. H. Werner and S. Bhatt,
   *Quantum Algorithms for the Minimum Steiner Tree problem with application
   to Binary Near-Perfect Phylogenies*, arXiv:2510.09911.
   https://arxiv.org/abs/2510.09911
   https://arxiv.org/html/2510.09911v1
   Section 2.2 reviews the 2007 algorithm and its 21^q bound. Section 3 gives a
   quantum improvement under a QRAM model. This is a distinct computational
   model and is not a classical recurrence lower bound. We inspected it to
   avoid confusing an already published quantum improvement with new work.

## Additional literature closure discovered during selection

Question `gusfield2010.3` is already addressed by R. Gysel and D. Gusfield,
*Extensions and improvements to the chordal graph approach to the multistate
perfect phylogeny problem*, IEEE/ACM TCBB 8(4), 912–917, 2011,
https://doi.org/10.1109/TCBB.2011.27,
https://pubmed.ncbi.nlm.nih.gov/21301033/.
The abstract explicitly describes arbitrary-state Character Removal through
chordal triangulations and the Missing-Data Character-Removal separator method.
The author's software page lists OptimalCR:
https://csiflabs.cs.ucdavis.edu/~gusfield/software.html.
That question was not chosen as a new research result or bundled into this PR.

## Novelty boundary

Searches included the exact paper titles, `phylogeny 324/17`, `phylogeny 19.058`,
and the 20.12 and 21 recurrence bounds. No earlier source for the sharper
recurrence envelope was located. Failure to find one is not proof of novelty.
All claims of historical resolution belong to the cited 2007 authors.
