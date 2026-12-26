# Source and statement audit

Schwartz defines alignments up to homology equivalence in Eqs. (3.1)–(3.3), counts residues with changed partners or gap assignments in Eq. (3.11) and Proposition 2, and sums pair projections in Eqs. (3.13)–(3.14). Chapter 6, p. 109, asks for predefined class weights without losing the metric. The weighted model reproduces Eq. (3.11) at match weight two and gap weight one. Its residue and word examples use global one-to-one matchings. The dissertation's Chapter 5 separately defines a many-to-many word model. [Berkeley dissertation](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2007/EECS-2007-39.html)

AMAP and FSA use posterior match and gap probabilities. The `ComputeAlignment` grid in Debian's AMAP `2.2+git20080214.600fc29+dfsg-2` has a global gap factor in its interior transitions and initializes the border scores to zero. Its `AlignDag` routine ranks column merges from the posterior matrices. FSA's Text S1 expresses the expected correct match and gap objective; its multiple-sequence annealing is a greedy search. The class-weight decoder here minimizes the pairwise expected distance over the complete grid for given marginals. [AMAP paper](https://doi.org/10.1093/bioinformatics/btl311) · [Debian `ProbabilisticModel.h`](https://sources.debian.org/src/amap-align/2.2%2Bgit20080214.600fc29%2Bdfsg-2/align/ProbabilisticModel.h/#L1820) · [Debian `MultiSequenceDag.h`](https://sources.debian.org/src/amap-align/2.2%2Bgit20080214.600fc29%2Bdfsg-2/align/MultiSequenceDag.h/#L1725) · [FSA](https://doi.org/10.1371/journal.pcbi.1000392)

Edgar uses structural class labels, coverage and residue correspondence to evaluate benchmarks. The unit-weight metric-radius proposal uses a distance-indexed search over joint alignments. The class-weight results address metric separation for a fixed weighting and exact pairwise posterior optimization. [Edgar](https://doi.org/10.1093/nar/gkp1196) · [Metric-radius PR #1608](https://github.com/vltanh/phylogenetics-open-questions/pull/1608) · [Frozen source revision](https://github.com/vltanh/phylogenetics-open-questions/pull/1634/commits/c5c3aa365f288b7944964ffb128d946f873e9b06)

## Lean scope

| Declaration in `WeightedAMA` | Manuscript correspondence |
| --- | --- |
| `signed_pseudometric_iff` | Theorem 1, arbitrary signed weights when both rows have at least two positions |
| `singleton_left_metric_iff`, `singleton_right_metric_iff` | Theorem 1, the star-spoke criterion for a singleton row |
| `metric_one_one` | Theorem 1, the one-by-one space |
| `agreement_constant_iff` | Theorem 3, endpoint additivity characterizes constant-minus-distance agreement |
| `additive_separation` | Theorem 3, exact least distance for nonnegative endpoint-additive weights |
| `posterior_risk_order` | Theorem 4, expected distance and gain ordering for normalized weights |
| `increasing_matching_last_step` | Theorem 4, the final-position split used in the prefix recurrence |

The manuscript proves the alternating-component decomposition, minimum-cost path characterization and prefix-cost recurrences for general nonnegative weights. It also gives the class-weight linear constraints and the multiple-alignment metric lift. The Python reference computes the path margin, returns attaining matchings, and computes exact pairwise posterior optima from given match marginals. The Lean declarations cover the signed weight condition, the short-row cases, endpoint-additive separation and the algebra and last-step split for the decoder.
