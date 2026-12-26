# Source and prior work

The source is [Warnow, *Computational Phylogenetics*, Chapter 9](https://www.cambridge.org/core/books/abs/computational-phylogenetics/multiple-sequence-alignment/A7077AEFB6629271B0ABF6AD9C978547),
§9.16.3, p. 220. The paragraph after Table 9.11 contrasts MUSCLE
and MAFFT on Indelible 10K, then asks for alignment evaluation
criteria predictive of phylogenetic accuracy. Its wording matches
the catalogue quotation and the indexed book text. The original
numbers are in [Nguyen et al. (2015), Table 2](https://link.springer.com/article/10.1186/s13059-015-0688-z#Tab2).
The table defines SP-error as the average of the false-negative
and false-positive pairwise homology rates. Warnow's earlier
[review, pp. 6–7 and 52](https://tandy.cs.illinois.edu/warnow-mage-paper.pdf)
distinguishes alignment scores from tree error and expresses the
same concern.

[Ogden and Rosenberg (2006)](https://academic.oup.com/sysbio/article-abstract/55/2/314/1623777)
report average associations and individual counterexamples in
simulation. [Simmons, Müller and Webb (2011), Fig. 3 and discussion](https://doi.org/10.1111/j.1096-0031.2010.00333.x)
give concrete alignment bias mechanisms and discuss earlier
examples. [Chang, Di Tommaso and Notredame (2014)](https://academic.oup.com/mbe/article/31/6/1625/2925802)
propose a local alignment-reliability score for phylogenetic use
and test it empirically. These results give different guarantees
from an attainable region for homology scores at every fixed
optimal topology or a per-instance split-error certificate.
The common-mechanism likelihood argument uses the constant-site
effect credited by [Roch (2006), Section 2](https://arxiv.org/pdf/math/0504378v2)
to Tuffley and Steel.

The catalogue, open and closed PRs (titles, branches, historical
mapping and changed paths) and primary sources were screened for
the question ID, SP-error, total-column score, and alignment-induced
phylogenetic errors. No earlier answer to this stable ID was found
as of 3 December 2026.

The proof explains how pair and column counts can favor different
alignments on identical sequences. It does not identify the
columns responsible for the original MAFFT/MUSCLE reversal. The
split-error certificate applies to parsimony and depends on a
specified reference topology.
