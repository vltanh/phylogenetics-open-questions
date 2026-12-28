# Source and prior work audit

## Exact question and denominator

Layeb, Meshoul and Batouche, Section 6, PDF p. 7, propose focusing refinement
on poorly aligned blocks to reduce runtime. Section 4.4 presents a genetic
search and updates its global best by comparing a score. Section 4.5,
Eq. (5), scores the candidates with weighted library consistency divided by
weighted length. It calls Len the length of the multiple alignment. The
benchmark SPS and CS in Sections 4.5–5 are reference-alignment statistics.
[Original conference PDF](https://www.cecs.uci.edu/~papers/ipdps06/pdfs/1568978640-PDSEC-paper-1.pdf)
and [DOI](https://doi.org/10.1109/ipdps.2006.1639617).

Notredame, Holm and Higgins, p. 410 and Eq. (1), describe the denominator
through the lengths of projected pairwise alignments. Figure 1, p. 411,
explains the residue-pair library reward and pair weight. This distinction
can matter when a column is empty for a particular pair of rows. The draft
analyzes projections after deleting double gaps and also the common-column
length used in the description of Eq. (5). Both keep the same weighted
library-match numerator. [Original COFFEE article](https://doi.org/10.1093/bioinformatics/14.5.407).

## Prior refinements and chaining

Wang and Lefkowitz identify fuzzy blocks near gaps, realign them with
T-Coffee, then apply a COFFEE-optimized population search. Methods and
Fig. 1 specify the block and mutation rules. Results, the simulated-data
subsection and Table I assess alignment improvement against a synthetic
reference. Their stopping rule counts successive generations with no
observed improvement. This directly realizes the general idea of applying
genetic effort to weak blocks. The new certificate bounds improvement of the
full ratio for an arbitrary library and candidate block, including the
fixed outside score. [GenAlignRefine](https://doi.org/10.1186/1471-2105-6-200).

Abouelhoda and Ohlebusch, Sections 2 and 4.2.1, formulate sparse chaining with
an (L_infty) gap cost for fragments and use diagonal geometry to speed up
range queries. Their $L_infty$ cost is the least number of columns required
to fill a fragment gap. The draft reduces projected COFFEE residuals to that
type of optimum, specializes the range queries to one coordinate when all
supported pairs are already collinear, and uses pairwise relaxation to
certify full-score skips. [Chaining algorithms](https://doi.org/10.1016/j.jda.2004.08.011).

The all-state repository search checked `layeb2006.3`, the paper title,
and related refinement and COFFEE searches. Nearby drafts treat a
weighted affine alignment objective at fixed profile splits and an exact
COFFEE two-profile merge. Those contributions are complementary to
screening any proposed block and either length convention before a local
oracle runs. [Affine block refinement](https://github.com/vltanh/phylogenetics-open-questions/pull/1455)
and [COFFEE profile merge](https://github.com/vltanh/phylogenetics-open-questions/pull/1456).

## Remaining scope

The block screen preserves a strict score improvement and the best single
replacement score for an exact local oracle. Testing the native search's
workload and wall-clock time, optimizing several dependent replacements at
once, and estimating gains in external alignment accuracy are open.
