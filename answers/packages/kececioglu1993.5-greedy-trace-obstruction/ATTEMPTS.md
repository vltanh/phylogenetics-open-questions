# Screening and stalled direction

## Indel-parsimony LP approximation: `chindelevitch2006.2`

Before selecting this question, the alignment track examined whether the original indel-parsimony LP admits a provable approximation bound or a growing integrality-gap family. The primary source was Chindelevitch et al., *On the inference of parsimonious indel evolutionary scenarios*, [DOI 10.1142/S0219720006002168](https://doi.org/10.1142/S0219720006002168).

The explored formulation tracks endpoint states, whether an indel remains active since the last common-present anchor, and new event starts. A proposed gap construction tried to let fractional event activity persist across many anchors. The obstacle is that constraints forcing common-present ancestral states also force resets or other costs, preventing the claimed cheap fractional solution. No family with a certified growing gap was found.

A possible half-integrality/rounding argument was also explored. Numerical experiments in a weighted variant did not support the needed universal half-integrality property. These experiments were exploratory, without exact optimality certificates, so they are not asserted as a theorem or as evidence about the precise unit-cost question. No approximation theorem, integrality-gap theorem, or hardness reduction was established.

The unresolved work is to give either a valid family respecting all reset constraints or a rounding theorem whose structural assumptions are proved. This direction was paused rather than packaging an unproved graph-to-model bridge.

## Pivot to `kececioglu1993.5`

The 1993 question has an explicit local choice rule. The first useful construction was a clique of singleton sequences competing with a two-character sequence. Increasing the singleton-to-`Y` weights by one per index makes every forced choice unique, preserves a balanced parity suffix, and eliminates dependence on tie breaking. Scaling the clique and matching weights together keeps their ratio at most four.

The strongest robust result packaged here is the unique-prefix theorem and the `72n` bound for **every** legal continuation. Finite checks yield sharper constants in the small tail, but those observations are not needed for the unbounded approximation gap and are not promoted to additional general theorems.

## Remaining open directions

The original question also permits a simple variant. Fixed-terminal cuts, retained-weight objectives, and lookahead are not ruled out. The general constant-factor approximability question `kececioglu1993.4` is unaffected. These remain the natural next targets after the specific greedy rule is excluded.
