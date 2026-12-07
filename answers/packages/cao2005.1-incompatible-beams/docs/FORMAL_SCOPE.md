# Lean scope

| Manuscript result | Lean declaration |
| --- | --- |
| Lemma 1, unique unpadded pairwise alignments, scores and source runs | BeamDependence.source_pair_optima |
| Proposition 2, necessity of consistent order for disjoint full-height beams | BeamDependence.kept_beams_order |
| Theorem 3, exact sources and channels for both harvesting conventions at the source score | BeamDependence.strongest_unpadded |
| Theorem 3 and Proposition 4, distinct completions and existence for arbitrary padding | BeamDependence.incompatible_completions, BeamDependence.padded_completions |
| Theorem 3, stage-zero source-pair dependence with feasible completions | BeamDependence.stage_zero_changes_output |

Pairwise and multiple alignments are lists of columns containing optional residues. Pair paths represent exactly the valid projected rows, and the score table returns all ties and bounds every competing alignment. Exact substring channels use zero-based positions and the stated Swing radius.

The manuscript establishes sufficiency of the common-order condition for disjoint beams and persistence of the forced source choices under arbitrary padding and the broader linear-score range. The Python checks use synthetic rows. The formal rule models the 2005 exact cut-preserving description. Later versions with a separate refinement procedure are outside the scope.
