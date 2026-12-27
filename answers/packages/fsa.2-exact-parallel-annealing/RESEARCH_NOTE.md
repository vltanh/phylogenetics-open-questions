# Research note for fsa.2

Bradley et al., Methods p. 7, describe parallel posterior computation
and single-node sequence annealing. Text S1, §7, pp. 20–23, specifies
the highest-priority consistent column pair, and Theorem 7.2 gives the
ratio of the sums of cross-column match and gap terms. A legal merge
contracts vertices of a strict sequence-order DAG. A topological order
of its quotient displays the alignment.
[Main paper](https://doi.org/10.1371/journal.pcbi.1000392) and
[Text S1](https://gensoft.pasteur.fr/docs/fsa/1.15.9/supplementary.pdf)

The FSA 1.15.9 source archive has SHA-256
`c3a845122e08f5e3c0fb96ef5133270a386c4ac6198856fc56aa2a796c0a6377`.
In `src/annealing/alignment_DAG.cc`, lines 149–216 give the ratio
reweighting, lines 219–273 give the maxstep cross-pair average,
lines 638–699 seed singleton edges from nonzero stored matches, and
lines 832–900 reweight and reinsert heap candidates before checking
consistency. In `src/annealing/alignment_DAG.h`, lines 436–438 compare
numeric heap weights. In `src/fsa/fsa.cc`, lines 425–430 select the
ratio routine even in maximum-sensitivity mode. The mathematical result
applies to exact ratio priorities and to the maxstep formula under
the same aggregation hypotheses. The native fixture replay uses the
ratio driver. The trace theorem specifies a stable tie key and leaves
native heap tie choices, floating-point arithmetic and refinement
outside its hypotheses.
[Debian upstream archive](https://deb.debian.org/debian/pool/main/f/fsa/fsa_1.15.9+dfsg.orig.tar.xz)

Schwartz and Pachter, §2.1, define the sequence-annealing precursor and
its priority. Pearce and Kelly give the topological ordering algorithm
that FSA uses for serial candidate checks. Morgenstern et al. study
cyclic consistency among sets of fragment columns and repairs based on
cuts. Blelloch, Fineman and Shun batch greedy matching with a fixed
priority order. The present batch criterion accounts for priority
reweighting and precedence paths of the current alignment.
[AMAP](https://doi.org/10.1093/bioinformatics/btl311) ·
[Pearce–Kelly](https://doi.org/10.1145/1187436.1210590) ·
[DIALIGN consistency](https://doi.org/10.1093/bioinformatics/btq082) ·
[Parallel greedy matching](https://arxiv.org/abs/1202.3205)
