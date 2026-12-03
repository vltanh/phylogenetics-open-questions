# Source and prior work

- Lopes and Moritz (2006), Sections 2.1–2.2, Eq. (1), and
  Conclusion p. 429. The graph chromosome encodes a
  variable-length lattice path. The paper evaluates decoded
  chromosomes by unweighted BLOSUM SP, using progressive gap
  penalties in selection and fixed gap penalties in one
  elitism score. Its conclusion explicitly suggests weights
  and a more suitable alignment measure.
  [Original question](https://doi.org/10.1007/11785231_45)
- Notredame, Holm and Higgins (1998), pp. 409–411, Eqs.
  (1)–(2), and Table 1. COFFEE counts candidate residue-index
  pairs also present in a fixed pairwise library. Percent-
  identity weights multiply the hit counts and candidate
  pair projection lengths before the global ratio is taken.
  The authors implement the criterion in SAGA and compare
  with independent structural alignments.
  [COFFEE primary source](https://doi.org/10.1093/bioinformatics/14.5.407)
- Gondro and Kinghorn (2007), pp. 964–982. This paper names
  and describes the software MSA-GA used by Amorim et al.
  Lopes and Moritz's 2006 graph chromosomes are a separate
  implementation.
  [MSA-GA primary source](https://pubmed.ncbi.nlm.nih.gov/18058716/)
- Amorim et al. (2015), Sections 3–5, Eq. (1), Fig. 1 and
  Table 1. The program is identified by reference [4] as
  Gondro and Kinghorn's MSA-GA. A Needleman–Wunsch library
  supports new fitness scores and BAliScore provides
  external evaluation on BAliBASE Reference 1. The printed
  equation uses weighted candidate pair projection lengths
  in the denominator. The adjacent prose and figure
  describe the aggregation in different terms, so the
  transfer in this draft uses the printed equation and the
  original COFFEE definition. Directly comparing the table
  entries gives 12 wins for COFFEE out of the 15 entries
  across the two lower-similarity columns, versus a stated
  81% in prose, and three out of seven for the higher-
  similarity column. Section 5 postpones runtime work.
  [Publisher](https://doi.org/10.1088/1742-6596/574/1/012104)
  [Full primary text](https://repositorio.unesp.br/server/api/core/bitstreams/31f6e368-38ba-45c0-b754-f10923625843/content)
- Amorim et al. (2018), Section 2.2, Figs. 2–4, Sections
  3.1–3.2 and Tables 1–2. The later article also uses
  Gondro and Kinghorn's MSA-GA. It restricts scoring by a
  column-position lock for nucleotide data and compares
  the modified score, standard COFFEE and WSP on BAliBASE-
  derived nucleotide references and BRAliBASE. It reports
  PREFAB-Q accuracy on those references.
  [Follow-up](https://doi.org/10.1016/j.compbiolchem.2018.04.012)
  [Full primary text](https://repositorio.unesp.br/server/api/core/bitstreams/64e29176-2f5b-4809-a63f-7ec9745b4cf2/content)
- Altschul, Carroll and Lipman (1989) derive weights for
  related observations on a tree and are cited by Lopes
  and Moritz. Bonizzoni and Della Vedova (2001), Lemma 3,
  show duplicate-row synchronization for metric SP. Dinkelbach
  (1967) supplies the parametric fractional-programming
  reduction. The present package uses exact duplicate classes
  with a varying pair-length denominator and an exact graph
  fitness operator.
  [Tree weights](https://doi.org/10.1016/0022-2836(89)90234-9)
  [Duplicate rows](https://doi.org/10.1016/S0304-3975(99)00324-2)
  [Ratio optimization](https://doi.org/10.1287/mnsc.13.7.492)

Repository and all-state PR searches included the exact ID,
`lopes2006`, `MSA-GA COFFEE`, replication invariance and
alignment F-score terms. PR #1493 addresses a different
objective in the Lopes affine crossover question. PR #1446
addresses generation parallelism in HGA-COFFEE. The
`clustalw.6` package already audits the use of a fixed
CLUSTAL W library and the original COFFEE objective.
`gramm2003-consensus.27` treats duplicate rows under
normalized Hamming SP, with an input-count denominator.
We found no prior benchmark of exact duplicate-class COFFEE
in the native Lopes–Moritz GA.
[PR #1493](https://github.com/vltanh/phylogenetics-open-questions/pull/1493)
[PR #1446](https://github.com/vltanh/phylogenetics-open-questions/pull/1446)
