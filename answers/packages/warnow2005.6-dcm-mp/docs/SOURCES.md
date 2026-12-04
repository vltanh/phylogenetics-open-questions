# Source audit

- Warnow, *Large-scale phylogenetic analysis*, 2005 Handbook chapter.
  The author PDF title is *Disk Covering Methods: improving the accuracy
  and speed of large-scale phylogenetic analyses*. Sections 1.3.3 and
  1.7.2 give the SCM collision and threshold rules. Sections 1.7.3–1.7.4
  describe sampled thresholds, greedy triangulation, parsimony scoring,
  and the open consistency issue. [Author PDF](https://tandy.cs.illinois.edu/dcm-chapter.pdf) · [Institutional record](https://experts.illinois.edu/en/publications/large-scale-phylogenetic-analysis/)
- Nakhleh et al., *The Performance of Phylogenetic Methods on Trees of
  Bounded Diameter*, §4, state that DCM-NJ+MP can be inconsistent because
  MP can choose the wrong tree. The cited paragraph has no worked
  candidate-generation argument. The new proof explicitly produces
  a candidate that beats the true tree at the selected threshold.
  [Original manuscript](https://citeseerx.ist.psu.edu/document?doi=00508dcaf4ff3e5517cecd447b8c9fda5c0fc30b)
- Nakhleh et al., PSB 2002 §3.3, and Moret–Roshan–Warnow, WABI 2002
  §3.5, give the binary refinement model and the separate selection
  by MP. The proof specifies the behavior required of that refinement
  at a star and leaves the exact historical heuristic implementation open.
  [PSB source](https://www.cs.unm.edu/~moret/psb02b.pdf) · [WABI source](https://www.cs.unm.edu/~moret/wabi02b.pdf)
- Felsenstein (1978) gives long-branch attraction for global MP.
  Atteson (1999) gives NJ's half-minimum-edge distance guarantee,
  which is used for the complete threshold in the repaired selection rule.
  [Felsenstein](https://doi.org/10.2307/2412923) · [Atteson](https://doi.org/10.1007/PL00008277)

Repository and open/closed PR searches found no answer for the
exact stable question ID. PR #1616 develops a TBR search to
compare with DCM-NJ+MP. It does not establish whether the
DCM candidate set exposes the long-branch alternative.
