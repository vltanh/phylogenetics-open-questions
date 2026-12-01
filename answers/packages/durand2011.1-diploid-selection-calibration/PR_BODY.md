## Question and status

`durand2011.1` asks for the law of ABBA–BABA D under selection. **Partial for the full biological
question; Claimed complete for the specified diploid viability model and independent finite-locus
sampling experiment.** One directory only: `durand2011.1-diploid-selection-calibration`.

## Result and continuation

The original draft gives exact population contrast calibration, the sharp spectrum range,
classification of spectrum-independent one- and two-sister fitness models, and arbitrary multiplicative
selection episodes. This continuation completes the independent finite-locus experiment:

- Exact normalized ternary count law, including uninformative outcomes; conditional D tails and a
  count-table calculator.
- Exact sampled-ratio expectation via leave-one-out weights, an exact pairwise bias decomposition,
  and a common-fitness ordering criterion.
- An open biological family in which sampling reverses the sign of the mean. For fitnesses
  `(1,2,1)`, initial frequencies `1/10,7/10`, and third-population frequency `z>52/189`,
  `D*=13/4695>0` but `E[Dhat | M>0]=(52-189z)/(18780-2835z)<0`.
  At the interior choice `z=9/10`, this mean is `-1181/162285`.

This directly resolves the previous ratio-of-expectations limitation. It does not integrate selected
genealogies, drift, linkage or unknown fitness/frequency distributions. The original selection question
therefore remains Partial.

## Prior work and audit

Repository history and all-state PR/literature searches preceded this question's original work;
continuation screening covered 402 remote refs. The existing `kolbow2026.1` screening note concerned
selection literature, with no previous original theorem package for this question. Classical viability
selection, existing D-statistic analyses, generic Poisson-multinomial convolution and ratio-estimator
bias are credited. A selection-specific finite-locus sign-reversal law is the retained claim; no new
general convolution or probability method is claimed.

## Deliverables and verification

Updated paper TeX/PDF, exact rational calculators and examples, independent checks, matching Lean
proof source, 57-target independent Palomar Challenge/Solution, v0.4 metadata, comparator and pins.
All eleven numbered manuscript results have source proof drafts.

The existing 7,311 checks pass. New checks enumerate 9,658 ternary words, compare 286 nondegenerate
and four undefined experiments, 1,430 exact tails, 890 leave-two-out identities, 400 common-fitness
pairs, and 203 biological-family cases. Independent review reproduced the threshold, interior reversal,
and conditioning probability. All 57 target headers and definitions synchronize, admission checks and
official v0.4 metadata validation pass.

**Lean compilation, kernel replay, runtime axiom audit, Comparator/NanoDa, human expert review and
external Palomar submission have not been performed.** This is a source-reviewed proof draft.
