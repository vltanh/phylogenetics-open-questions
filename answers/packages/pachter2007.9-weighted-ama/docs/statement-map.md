# Source and statement audit

- Schwartz gives the homology equivalence in Eqs. (3.1)–(3.3), the original
  unweighted alignment metric in Eq. (3.11) and Proposition 2, and its MSA
  lift in Eqs. (3.13)–(3.14). Chapter 6, p. 109, specifically asks for
  predefined class weights while keeping the metric. The new objective uses
  the same equivalence, fixes its weights before comparison and reproduces
  Eq. (3.11) at match weight two and gap weight one. [Dissertation](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2007/EECS-2007-39.html)
- AMAP and FSA both optimize posterior scores built from match and gap
  probabilities. Edgar distinguishes benchmark criteria for structurally
  conserved and more variable regions, including structural class labels.
  The draft instead tests exact separation and triangle inequalities for
  supplied weights. [AMAP](https://doi.org/10.1093/bioinformatics/btl311) · [FSA](https://doi.org/10.1371/journal.pcbi.1000392) · [Edgar](https://doi.org/10.1093/nar/gkp1196)
- Repository and all-state exact-ID searches found no earlier package for
  the class-weight question. The AMAP metric-radius proposal uses fixed
  unit residue weights and a different distance-indexed multiple-alignment
  search. [Metric-radius PR #1608](https://github.com/vltanh/phylogenetics-open-questions/pull/1608)
- Lean states the signed classification, singleton cases, minimal
  separation by an ordered path, the two path-cost recurrences and the
  equivalence of positive path costs with strict separation. It states
  the endpoint-additive characterization and the risk ordering used by
  the prefix decoder. The paper gives complexity, the weight-design
  constraints and the metric on multiple homology alignments.

The shared definitions and twelve theorem statements agree between the
repository draft and Palomar modules. All twelve proofs contain explicit
`sorry` placeholders. Lean and Comparator compilation were deferred.
