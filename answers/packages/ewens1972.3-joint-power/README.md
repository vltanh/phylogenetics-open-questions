# Exact joint neutrality tests with shared allele identities

The Ewens conditional count law with a specified transition kernel yields exact tests for joint data. In the spatial and serial experiments on polymorphic rows of four copies with a common favoured label, a shared-majority rule is most powerful at small sizes for every selection multiplier above one and strictly beats all tests based only on row entropies. In the independent-locus example, combining the entropies strictly beats either alone. An event bound allows unknown ancestral weights, and matched reference panels permit conditional permutation calibration.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/ewens1972.3.json) · [Published comparisons](../ewens1972.3-joint-neutrality-tests/README.md)

## What the tests use

The spatial and serial rules retain common allele labels across observations. The multilocus example combines concentration measurements using independent orientations at the loci. The uniform power comparisons use a specified starting tilt, a finite transmission law and observation restricted to polymorphic rows. A separate agreement test allows arbitrary weights on the hidden parental states.

## Reproduction

Run `python3 -B check.py` with Python 3.10 or later. The program evaluates the joint laws and entropy summaries, checks the polynomial signs by interpolation, and compares the answers with the [exact results](results.json). Masses use the order $A,B,C,D,E$ of Section 4. The `single` array gives the best powers based on each row separately. The `entropy` and `full` entries give power and the likelihood-ratio steps used at size $1/20$. Each step lists the ratio, neutral mass and randomization probability. The `shared` values are conditional probabilities of a matching majority given two skew rows. They reflect an arbitrary label convention in the independent-locus design.

## Verification

[Conditional laws](lean/JointNeutrality/Ancestry.lean) · [Thresholds](lean/JointNeutrality/Cut.lean) · [Power](lean/JointNeutrality/Power.lean) · [Event bounds](lean/JointNeutrality/Event.lean) · [Uniform comparisons](lean/JointNeutrality/Uniform.lean) · [Reference panels](lean/JointNeutrality/Panel.lean)

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The audit covers the library and [Solution](lean/palomar/JointNeutrality/Solution.lean). The independent [Challenge](lean/palomar/JointNeutrality/Challenge.lean) contains statement placeholders.

The paper supplies the data interpretation, the reduction to classes of count pairs and the exchangeability argument. Lean checks the comparison principles and the exact arithmetic on those classes. The script evaluates the power table separately.

## Proof map

| Declaration in `JointNeutralityChallenge` | Manuscript or source |
|---|---|
| `all_loci` | Theorem 3, polynomial ordering for every multiplier above one |
| `all_sequence` | Theorem 3, polynomial ordering for every multiplier above one |
| `all_sisters` | Theorem 3, polynomial ordering for every multiplier above one |
| `robust_sisters` | Section 4, conditional alternative beyond the neutral envelope |
| `fractional` | Theorem 3, strict comparison of majority and coarsened ratios |
| `mean_mix` | Sections 1 and 2, mixture, conditioning and marginalization |
| `law_mix` | Sections 1 and 2, mixture, conditioning and marginalization |
| `mix_level` | Sections 1 and 2, mixture, conditioning and marginalization |
| `collapse` | Sections 1 and 2, mixture, conditioning and marginalization |
| `blind` | Sections 1 and 2, mixture, conditioning and marginalization |
| `law_cond` | Sections 1 and 2, mixture, conditioning and marginalization |
| `restrict_mean` | Sections 1 and 2, mixture, conditioning and marginalization |
| `cancel` | Sections 1 and 2, mixture, conditioning and marginalization |
| `cutoff` | Section 2, calibration at a score cutoff |
| `size_test` | Section 2, calibration at a score cutoff |
| `calibrate` | Section 2, calibration at a score cutoff |
| `optimal` | Theorem 1, power and equality |
| `equality` | Theorem 1, power and equality |
| `crossing` | Theorem 1, power and equality |
| `two_rates` | Theorem 2, sharp conditional event bound |
| `sharp` | Theorem 2, sharp conditional event bound |
| `event_identity` | Theorem 2, sharp conditional event bound |
| `robust` | Theorem 2, sharp conditional event bound |
| `best_score` | Section 2, optimality and power after taking summaries |
| `most_powerful` | Section 2, optimality and power after taking summaries |
| `coarse_bound` | Section 2, optimality and power after taking summaries |
| `selected_event` | Section 2, optimality and power after taking summaries |
| `ewens` | Section 1, ordered compositions and joint laws |
| `joint_null` | Section 1, ordered compositions and joint laws |
| `predictive` | Section 1, ordered compositions and joint laws |
| `conditional_bound` | Section 3, conditioning with arbitrary mixing weights |
| `hidden_parent` | Section 4, envelope under a hidden parent |
| `event_gap` | Section 3, identical summary laws |
| `impossible` | Section 3, convex combinations of nulls |
| `spatial_law` | Section 4, exact rational class masses and ordering at multiplier four |
| `spatial_power` | Section 4, exact rational class masses and ordering at multiplier four |
| `serial_law` | Section 4, exact rational class masses and ordering at multiplier four |
| `serial_power` | Section 4, exact rational class masses and ordering at multiplier four |
| `loci_law` | Section 4, exact rational class masses and ordering at multiplier four |
| `loci_power` | Section 4, exact rational class masses and ordering at multiplier four |
| `scale_ratio` | Section 5, algebraic comparisons with published tests |
| `reference_scale` | Section 5, algebraic comparisons with published tests |
| `common_founder` | Section 5, algebraic comparisons with published tests |
| `shared_scale` | Section 5, algebraic comparisons with published tests |
| `independent` | Section 5, algebraic comparisons with published tests |
| `reference_choice` | Section 3, exact calibration after mixing |
| `monotone_score` | Theorem 1, nondecreasing score ratios |
| `matched` | Section 3, conditional calibration and power |
| `conditional_gain` | Section 3, conditional calibration and power |
| `separation` | Theorem 1, strict loss at some size |
