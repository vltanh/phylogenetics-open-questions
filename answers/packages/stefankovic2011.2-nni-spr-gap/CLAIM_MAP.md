# Reading the mixing proof

The [article](docs/paper.pdf) compares chains on a common topology distribution. The [Challenge](lean/palomar/NNISPRGap/Challenge.lean) defines that experiment. The [Solution](lean/palomar/NNISPRGap/Solution.lean) connects its statements to declarations in `lean/NNISPRGap`.

| Article | Declaration and module | Role |
| :--- | :--- | :--- |
| Main theorem | `five_taxa` in Concrete and `fixed_separation` in MainResult | The explicit five-leaf instance and the eventual bound for any construction with the specified geometry. |
| Theorem A | `joint_separation` in Polynomial | Joint sample size and branch scale with a uniform law on the change cube. |
| Theorem B | `uniform_proposal`, `metropolis_stationary`, `metropolis_drift` and `metropolis_mixes` | Proposal symmetry, balance, log drift and the quartic mixing bound. Both end results include this chain. |
| Lemma 1 | `five_leaf_trap` and `five_leaf_two_step_descent` in Core, `exact_cuts` in Reconstruct | The cherry score, escape by a leaf move, and strict descent from every nonoptimal core. |
| Lemmas 2 and 3 | Resample, Factors, Rare, Product, Parameters and BasicEstimates | Increment probabilities, likelihood comparison and the short branch regime. |
| Lemma 4 | `mixture_centered` in Population and `good_sample` in Concentration | Site probabilities, independent trials and simultaneous frequency bounds. |
| Lemma 5 | `trial_peak` in Trial and `floored_peak` in Optimizer | Localization of a maximum and a positive floor preserving its value up to the allowed factor. |
| Lemmas 6 and 7 | `charge_site` in Transfer and `edit_profile` in LocalGain | Site estimates and the profile gain for a local edit. |
| Lemma 8 | `sum_increments` in Convolution, `collapse_site` in Suppress and `projection_site` in Regraft | Suppression and the likelihood bound given the projection. The construction of the repair is in the paper. |
| Proposition 9 | `edit_five` in CoreChange, `five_geometry` in Example and `local_edits` in Lift | Edits on the actual five-leaf table and the reduction to local witnesses for general trees. |
| Lemma 10 and Equation (14) | `compare_integral` in Boxes, `eventual_integral` in LongRun and `uniform_covered` in Uniform | Lower bounds for integrated weights under full support and under the uniform cube law. |
| Equation (11) | `log_gain` and `log_range` in Comparisons | Log gain on the required moves and a bound for the potential. |
| Lemma 11 | `slow` in Trap | A small stationary flux implies a lower bound on worst-case distance. |
| Lemmas 12 and 13 | `heat_chain` in Bath, `log_drift` in Drift, `average_mixes` in Average and `fast` in Fast | The heat bath, its drift and conversion to a cubic bound from every start. |
| Joint event | `mixing_separation` in Separation | The same count event works for arbitrary weights within the prescribed profile bounds. |

The [formal audit](docs/REPORT.md) describes the geometric input in the case of a growing tree and the probabilistic meaning of the change cube.
