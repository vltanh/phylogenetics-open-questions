# Research note for perrodou2008.3

Perrodou, Poch and Thompson, Conclusion p. 14, propose combining
alignment algorithms to improve short motif placement, considering
structural, taxonomic or cellular context, and dedicated local scoring
for disordered interdomain regions. The p. 6 benchmark score counts
correctly aligned residue pairs in the motif region against the
corresponding number of reference pairs. It includes wildcard
positions and handles variable-length reference gap positions
separately. Here, one width and one fixed reference instance give a
common denominator on every complete reference draw. The raw pair vote
at zero penalty then gives expected source SPS after dividing by
that denominator. With optional missing labels or contextual
terms it is an explicit extended objective.
[Original paper](https://doi.org/10.1186/1471-2105-9-213)

The hardness ensemble is a distribution over valid whole
alignments, each fully aligning one motif instance per row at the
fixed reference. This goes beyond hardness with arbitrary scores
supplied as inputs. The exact cuts apply to the region after
label ordering, and the background screen has a finite error bound
under specified contextual null marginals, even with overlapping windows.

## Prior work

Exact and semantic all-state searches for perrodou2008.3,
perrodou2008, and “linear motif alignment” gave no active or closed
matching PR. The two other stable questions in this paper concern
experimental benchmark coverage and tuning.

- Wallace et al. (2006), Results and Methods, combine multiple
  aligners with M-Coffee and compare global alignments on BAliBASE,
  HOMSTRAD and PREFAB. Their consistency library is relevant to
  the voting idea, but they did not evaluate the BAliBASE Reference 9
  motif score or optimize this fixed-window placement objective.
  [M-Coffee](https://doi.org/10.1093/nar/gkl091)
- Davey et al. (2011), Algorithm, rank motif occurrences with
  conservation and disorder annotations. Davey et al. (2012),
  Materials and Methods and Fig. 5, score groups of conserved
  residues relative to local disorder-aware background and improve
  separation of annotated motifs from background in an ELM
  benchmark. They begin from MUSCLE orthologue alignments and
  filter gappy regions. These are progress on contextual scoring,
  distinct from joint re-placement of alternative motif instances.
  [SLiMSearch 2.0](https://doi.org/10.1093/nar/gkr402) ·
  [SLiMPrints](https://doi.org/10.1093/nar/gks854)
- Kolmogorov and Zabih, Theorems 4.1–4.2, establish binary regularity
  conditions for cut representation and hardness for nonregular
  energies. Schlesinger and Flach give a threshold encoding of
  multilabel problems. Garey et al. prove unweighted Max-Cut
  NP-complete. The present reduction keeps the full-alignment
  constraint and supplies a common candidate-order test and a
  computable regret certificate for the motif objective.
  [Graph-cut regularity](https://doi.org/10.1109/TPAMI.2004.1262177) ·
  [Threshold encoding](https://cmp.felk.cvut.cz/cmp/software/maxsum/) ·
  [Simple Max-Cut](https://doi.org/10.1016/0304-3975(76)90059-1)

The model is a partial answer. Empirical improvement on BAliBASE
Reference 9, fitting the biological context law, and extending the
placement model to variable-length motifs remain open.
