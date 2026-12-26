# Selection and literature audit

Catalogue snapshot: main commit 1c274921c61b55d0fc9e338b1316b51c467b7685; questions.tsv blob 50a1da98a46b37e1828da75c20c819fc547e8276. Of 6,598 parsed rows, 159 older (through 2009) theoretical open-question rows had empty listed known/draft/works fields. Exact ID code search and PR search returned no matches for needleman1970.1 immediately before branch creation. Parallel submissions can change this.

Earlier targets: gusfield2004-fine.1 was answered at graph level by Asano et al. (2006) and prior selection logs already note it. cavallisforza1967.12 was independently addressed in several concurrent PRs (484,489,492); yule1925.3 similarly had multiple parallel submissions. Do not duplicate them.

Primary source: https://bytes.usc.edu/cs270/docs/needleman-wunsch-1970.pdf, pp. 444 and 446, inspected including original necessary-path definition and fixed-composition null. The article describes nonnegative cell scores, optional directional gap costs and one- or two-word shuffling. Exact fixed-composition mass, tail and probability-order p-value are separated.

Prior work:
- Allison & Dix (1986), bit-string LCS frontier, https://par.cse.nsysu.edu.tw/resource/paper/2013/131204/1-s2.0-0020019086900918-main.pdf : row encoding is not novel.
- BMC Bioinformatics 6 (2005), 257, https://doi.org/10.1186/1471-2105-6-257 : empirical null score distributions from shuffling; fitted parametric curves.
- Exact Calculation of Distributions on Integers, with Application to Sequence Alignment, https://pmc.ncbi.nlm.nih.gov/articles/PMC2858568/ : exact distributions over alignments of fixed sequences, distinct from random input optimum.
- Statistical significance in biological sequence analysis, https://academic.oup.com/bib/article/7/1/2/262762 : global-score calibration and limitations.
Searches: exact distribution of optimum global alignment scores; exact permutation distribution alignment score fixed composition; LCS row automata and bit vectors. No exact antecedent of the particular combination identified; no priority claim. This is not a complete survey of all exact alignment statistics.

A direct finite enumeration trivially gives the distribution. The nontrivial strengthening is the bounded deterministic frontier with count-vector state and a compressed affine original-path recurrence. Arbitrary gap penalties use the exact archive version. No claim that the archive DP is subexponential, or that the compressed algorithm scales to long balanced inputs. 
