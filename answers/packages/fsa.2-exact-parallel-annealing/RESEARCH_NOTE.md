# Research note for fsa.2

Bradley et al., Methods p. 7, describe a parallel pairwise posterior
stage followed by sequence annealing on one node. The future aim is
to parallelize that latter stage. In Text S1, §7, pp. 20–23, the
algorithm repeatedly chooses the highest-priority consistent pair
of columns, updating that priority after changes in either endpoint.
Theorem 7.2 gives the ratio of summed match terms to summed gap
terms. A legal merge contracts vertices of the strict sequence-order
DAG. The displayed alignment is one linear extension.
[Main paper](https://doi.org/10.1371/journal.pcbi.1000392) and
[Text S1](https://gensoft.pasteur.fr/docs/fsa/1.15.9/supplementary.pdf)

I inspected FSA 1.15.9 using the Debian upstream-source archive
SHA-256 c3a845122e08f5e3c0fb96ef5133270a386c4ac6198856fc56aa2a796c0a6377.
In src/annealing/alignment_DAG.cc, lines 149–216 reweight the ratio
and lines 219–273 reweight the maxstep variant by dividing the
change by the number of cross pairs. Lines 631–689 initialize from
nonzero matches in sparse matrices and apply thresholds. Lines
811–900 reweight, filter and reinsert candidates. The comparator
in alignment_DAG.h lines 436–438 uses only numeric weight. We therefore
engineer a fixed stable tie key in the mathematical algorithm and
compare exact arithmetic. The method applies to maxstep with a
positive threshold as well as to the original ratio. Post-annealing
refinement and bitwise native executable parity are outside the scope.
[Debian upstream archive](https://deb.debian.org/debian/pool/main/f/fsa/fsa_1.15.9+dfsg.orig.tar.xz)

## Prior work and distinction

The exact fsa.2 all-state PR search returned no results. Searches
for sequence annealing, and for annealing with parallel, found
related packages. PR #1599 studies additional order-only joins
for a local alignment model. PR #1126 studies exact global
optimization of a posterior objective via blocks. PR #1374 and
#1582 study score barriers for other move classes. The question
here concerns the original homology contraction trace when scores
are updated after every accepted move.
[Order-only joins #1599](https://github.com/vltanh/phylogenetics-open-questions/pull/1599) ·
[Global optimization #1126](https://github.com/vltanh/phylogenetics-open-questions/pull/1126) ·
[Score barriers #1582](https://github.com/vltanh/phylogenetics-open-questions/pull/1582)

Schwartz and Pachter, §2.1, define the FSA precursor and its
priority. Pearce and Kelly give incremental topological ordering,
which FSA uses for serial candidate checks. Morgenstern et al.
study consistency of sets of fragment columns with directed cycle
criteria and cut-based repairs. Blelloch, Fineman and Shun batch
a fixed-order greedy matching. Here the matched pairs are only the
current batch, candidates are recomputed between rounds, and cycles
can arise collectively through existing precedence paths. The
circular examples show why independent endpoint checks or pairwise
conflict exclusions alone are insufficient.
[AMAP](https://doi.org/10.1093/bioinformatics/btl311) ·
[Pearce–Kelly](https://doi.org/10.1145/1187436.1210590) ·
[DIALIGN consistency](https://doi.org/10.1093/bioinformatics/btq082) ·
[Parallel greedy matching](https://arxiv.org/abs/1202.3205)
