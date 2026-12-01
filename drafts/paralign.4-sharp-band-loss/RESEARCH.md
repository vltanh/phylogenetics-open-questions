# Research and source audit

## Original question and intended scope

Catalogue row `paralign.4`, family **Scalable alignment**, year 2001, theoretical
further work: speed up the final Smith-Waterman step by restricting it to a band
of diagonals, with only moderate sensitivity loss. The source is Rognes's
discussion on p. 1652:

- Torbjørn Rognes, *ParAlign: a parallel sequence alignment algorithm for rapid
  and sensitive database searches*, NAR 29 (2001), 1647-1652.
  <https://doi.org/10.1093/nar/29.7.1647>
  <https://pmc.ncbi.nlm.nih.gov/articles/PMC31274/>

The original publisher PDF describes an affine-gap Smith-Waterman recurrence
with a general substitution matrix on p. 1648. The protein tests on pp. 1650–51
use BLOSUM50 with gap cost `10+2L` and BLOSUM62 with `11+L`, the latter being
the ParAlign default. The exact family uses the same affine scoring form and
its own two-letter substitution scores and gap parameters. The proposed band
on p. 1652 would restrict the final alignment of roughly the top 1% of database
sequences after heuristic screening. This package analyzes fixed-band score loss
on an already selected pair.

## Prior work checked

1. Chao, Pearson, Miller (1992), *Aligning two sequences within a specified
   diagonal band*, CABIOS 8, 481-487,
   <https://doi.org/10.1093/bioinformatics/8.5.481>.
   The primary abstract describes global and local optimization within a specified
   strip, linear space, and memory and speed improvements in its FASTA application.
2. Gibrat (2018), *A short note on dynamic programming in a band*, BMC
   Bioinformatics 19, 226,
   <https://doi.org/10.1186/s12859-018-2228-9>.
   The full primary article was read. It addresses random-error-based widths and
   global/semi-global optimality checks. The paper is not a proof that an arbitrary
   narrow band retains a uniform fraction of a local-alignment score.
3. Shaw and Yu (2023), *Proving sequence aligners can guarantee accuracy in almost
   O(m log n) time through an average-case analysis of the seed-chain-extend
   heuristic*, Genome Research 33, 1175-1187,
   <https://doi.org/10.1101/gr.277637.122>.
   Primary abstract and text establish the distinction between worst-case input
   bounds and stochastic guarantees. Its 2024 erratum corrects contact information,
   not its mathematics: <https://doi.org/10.1101/gr.279618.124>.
4. Current `bwa-mem3` documentation describes certified adaptive *seed extension*:
   <https://bwa-mem3.readthedocs.io/en/v0.15.0/whats-different/features.html>.
   This prevented treating generic first-exit certificates as a new idea. The
   implementation is not an object of the present theorem, and no comparison of
   its runtime or biological accuracy is made.
5. Rognes (2005), *ParAlign: rapid and sensitive sequence similarity searches*,
   NAR 33, W535–W539, <https://doi.org/10.1093/nar/gki423>. This follow-up
   describes parallel search and database improvements. It does not report the
   fixed-band sensitivity evaluation proposed in the 2001 discussion.

Targeted searches included "banded local alignment approximation ratio", "banded
local alignment worst-case score", "Smith-Waterman band certificate", "local
alignment diagonal band bound", and searches for ParAlign follow-ups. They did
not locate the formula `R + min(w,k-1)` for the present affine-gap family. This is
not an exhaustive novelty certification. The established observation that a band
can omit an optimal alignment is not presented as a new result.

The repository/PR screening was performed by the coordinating agent before the
assignment. No previous ParAlign question package was found. The earlier SATe-II,
edit-normalization, posterior-mask, alignment-cycle and normalized-SP questions
were excluded. `SELECTION.md` records the coordinating agent's selection snapshot.

## Attempts and choice

An initial constructive direction was adaptive band certification with an upper
bound on alignments leaving the band. Two issues made it a poor throughput choice:
generic potential/first-exit arguments already exist, and unseeded local
alignments can begin wholly outside the tested strip. A correct certificate must
bound such starts, so a seeded-extension proof cannot simply be reused. No new
general certificate algorithm is claimed from that attempt.

The selected direction asks a stronger clean worst-case question: can even an
oracle-selected translated band retain a uniform score fraction? Periodic
insertions create systematic diagonal drift. Choosing `X=A^(Rk)`,
`Y=(A^R C)^k`, match 1, mismatch -R and opening R-1/extension 1 yields two simple
state potentials. They bound *every* competing local alignment, including those
that insert compensating gaps to stay in the strip. This rules out an alternative
alignment escaping the intended obstruction, a gap in the informal drift-only
argument.

The resulting formula is exact at every `R,k,w`; it is not a simulation or a
fixed-size experiment. All band translations and all local starts are quantified.
The inverse target rule and reciprocal-factor family are proved, not extrapolated.

## Remaining questions

- Meaningful biological sensitivity guarantees require a stated evolutionary or
  database model. Score retention alone does not supply them.
- The family uses low-complexity strings; a guarantee after low-complexity masking
  needs a distinct input-class theorem.
- A moving corridor can follow a drifting alignment; this is outside a fixed
  band of diagonals and is not obstructed by the theorem.
- The general Smith-Waterman problem's complexity is not settled here. No
  subquadratic-time impossibility or hardware-speed claim follows merely from the
  score obstruction.
- A full-strip cell-count corollary could be derived from diagonal lengths and
  the score-target inverse. It is not needed for, or included among, the claimed
  formal results; no runtime lower bound is being smuggled into the paper.
