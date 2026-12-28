# CharacterEvidence Lean scope

| Manuscript component | Declaration in `CharacterEvidenceChallenge` |
| --- | --- |
| Matching and mismatching quartet probabilities and their ratio | `quartet_formula` |
| Strict increase for a homogeneous edge correlation | `homogeneous_monotone` |
| Correlation of weak observations under copying | `copy_correlation` |
| Attained interval without a fixed pairwise correlation | `copy_range` |
| Balanced and concentrated profile endpoints and attainment | `block_profile_bounds` |
| Affine certificate for a constrained likelihood ratio upper bound | `likelihood_ratio_upper` |
| Feasible opposed decisions at correlation one-fifth and the attained upper bound at one-half | `six_character_decisions` |

The manuscript and executable give the general fixed-correlation interval characterization by mixing pairs of profiles and its quadratic arithmetic cost. The Lean proof of the six-character maximum uses an explicit affine certificate over all profiles.

The [Comparator configuration](lean/palomar/CharacterEvidence/comparator.json) lists the theorem entry points. The [axiom audit](lean/scripts/Audit.lean) checks the Solution module.
