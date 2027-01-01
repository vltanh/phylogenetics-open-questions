# Proof guide

The [paper](docs/paper.pdf) asks how many sites on a shared gene tree suffice for CASTER. The [definitions](lean/CasterGTR/Defs.lean) and the declarations in the [Challenge](lean/palomar/CasterGTR/Challenge.lean) specify the observation laws, the scoring rules and the quantifiers in the recovery and failure statements. The [Solution](lean/palomar/CasterGTR/Solution.lean) supplies the proofs. The [Comparator targets](lean/palomar/CasterGTR/comparator.json) have prefix `CasterGTRChallenge`.

| Paper | Comparator targets | Proof in the library |
| --- | --- | --- |
| Main theorem, double match | `pair_means`, `trace_strict` | [Pair](lean/CasterGTR/Pair.lean) and [WeightedTrace](lean/CasterGTR/WeightedTrace.lean) give the mean and its strict order at fixed lengths. |
| Main theorem, species tree | `paired_law`, `paired_recovery`, `frequency_recovery` | [PairIntegrable](lean/CasterGTR/PairIntegrable.lean) and [PairEstimate](lean/CasterGTR/PairEstimate.lean) prove recovery with supplied frequencies or fitted common frequencies. [Global](lean/CasterGTR/Global.lean) states the comparison for the sampled tree. |
| Species caterpillar and its marginal | `locus_probability`, `caterpillar_law` | [PathDistribution](lean/CasterGTR/PathDistribution.lean) identifies the joint law of path lengths. [ColumnDistribution](lean/CasterGTR/ColumnDistribution.lean) and [SamplerBridge](lean/CasterGTR/SamplerBridge.lean) identify the column law and species split. |
| Main theorem, indistinguishability | `hidden_speeds`, `no_lumping`, `common_law`, `accuracy` | [SlowLimit](lean/CasterGTR/SlowLimit.lean), [Speed](lean/CasterGTR/Speed.lean), [Overlap](lean/CasterGTR/Overlap.lean), [HiddenLaw](lean/CasterGTR/HiddenLaw.lean) and [Concrete](lean/CasterGTR/Concrete.lean) give the star limit, interpolation, equality of experiments and example. |
| Theorem A, equal decays | `difference_mean`, `visible_iff_gap_pos`, `block_criterion`, `wins_of_modes` | [Repeated](lean/CasterGTR/Repeated.lean), [RepeatedScore](lean/CasterGTR/RepeatedScore.lean), [Accessible](lean/CasterGTR/Accessible.lean) and [ClassSpectrum](lean/CasterGTR/ClassSpectrum.lean) relate a positive squared minor to a repeated eigenvalue inside a class. |
| Theorem A, positive conclusion | `one_law`, `single_recovery` | [RepeatedTree](lean/CasterGTR/RepeatedTree.lean) transfers the gene quartet comparison to the species tree. |
| Theorem A, necessity | `singles_iff`, `simple_failure`, `classes_iff` | [Classification](lean/CasterGTR/Classification.lean) treats a rate profile given to the comparison. [Blocks](lean/CasterGTR/Blocks.lean) handles coincident decays across classes for a table fixed over rates. |
| Theorem B | `site_average`, `ratio_eq`, `fitted_recovery` | [Fit](lean/CasterGTR/Fit.lean), [MixedLaw](lean/CasterGTR/MixedLaw.lean), [MixedFactors](lean/CasterGTR/MixedFactors.lean), [MixedOrder](lean/CasterGTR/MixedOrder.lean) and [Reference](lean/CasterGTR/Reference.lean) identify the sample objective and prove recovery. |
| Theorem C | `fitted_reversal` | [Multiplier](lean/CasterGTR/Multiplier.lean) and [Reversal](lean/CasterGTR/Reversal.lean) give a strict reversed comparison and a wrong unique maximizer for every reference. |

## Further library results

The Tamura–Nei specialization is `CasterGTR.TN93.repeated_iff` in [TN93](lean/CasterGTR/TN93.lean). The strict clock calculation is `CasterGTR.ExactClock.consistent_plain` in [ExactClock](lean/CasterGTR/ExactClock.lean). For a known speed law, `CasterGTR.Calibration.KnownSpeed.identify` and `four_point` in [KnownSpeed](lean/CasterGTR/KnownSpeed.lean) prove identification from a conditional matrix and the quartet comparison after inversion.

The [formal audit](docs/REPORT.md) describes the use of relabelings, the scope of the sampler identity, the distinction between fixed and fitted comparisons and the arguments given in prose.
