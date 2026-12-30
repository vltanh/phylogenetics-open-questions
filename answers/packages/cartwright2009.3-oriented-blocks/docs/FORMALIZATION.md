# Proof map

The labels in the [paper](paper.pdf) and [its source](paper.tex) follow
the order below. Each target belongs to `OrientedBlocksChallenge`.
The [declaration map](theorem-map.tsv) records fully qualified names.
The audit follows dependencies through supporting declarations until it
reaches numbered results. References inside each paper proof agree with
these dependencies, grouped by label.

## Interpretation

- `em.letter` and `em.shared` are the stationary probabilities and the shared
  letter law. The latter is informative if it differs from the product law.
- `repeatedCycles` is a convolution power of the word-pair kernel.
  `lengthKernel` is its single-cycle length PGF. `sameObservations` requires
  equality on all word pairs including empty words.
- `deviation` compares first letters with the same tails. The slice
  identity fixes the private factors up to normalization. The comparison
  permits different earliest deletion lengths.
- `sharedMass` is the unconditional shared contribution at the minimum.
  `calibrated` requires an explicit statistic vanishing at independence
  with known exponential decay.
- `markedCycles` sums event multiplicities. `phasedWith` admits the input
  for a marked recurrence. `minimizes` specifies maximum absolute error
  over a finite set of word pairs.

See [scope](FORMAL_SCOPE.md) for the model assumptions and the distinction
between formal results and implementation checks.

| Paper label | Target | Proof module | Content |
| --- | --- | --- | --- |
| `prop:pulley` | `pulley` | [Clocks](../lean/OrientedBlocks/Clocks.lean) | Detailed balance makes the likelihood depend on the sum of the branch times. |
| `lem:sum` | `repeat_sum` | [Length](../lean/OrientedBlocks/Length.lean) | The weighted mass after a fixed count is a power of the cycle generating function. |
| `lem:sum` | `likelihood_prob` | [Length](../lean/OrientedBlocks/Length.lean) | The word-pair likelihood is a probability law. |
| `lem:sum` | `length_pgf` | [Length](../lean/OrientedBlocks/Length.lean) | The observed length generating function composes the count and cycle functions. |
| `lem:kernel` | `recover_kernel` | [Kernel](../lean/OrientedBlocks/Kernel.lean) | A known count law with positive chance of a cycle determines the cycle length law. |
| `lem:deconvolution` | `identify_cycle` | [Deconvolve](../lean/OrientedBlocks/Deconvolve.lean) | The full observation law determines the complete cycle kernel. |
| `lem:mixture` | `pair_mixture` | [Minimal](../lean/OrientedBlocks/Minimal.lean) | The shortest shared length isolates the shared block component of the word law. |
| `lem:mixture` | `minimal_pair_mixture` | [Minimal](../lean/OrientedBlocks/Minimal.lean) | The first letters at the minimal length have an explicit positive shared coefficient. |
| `lem:slice` | `identify_letters` | [Letters](../lean/OrientedBlocks/Letters.lean) | Unilateral words determine the stationary letter frequencies. |
| `lem:slice` | `deviation_slice` | [Contrast](../lean/OrientedBlocks/Contrast.lean) | A first-letter contrast isolates a single shared prefix and its private tails. |
| `lem:slice` | `informative_transfer` | [Informative](../lean/OrientedBlocks/Informative.lean) | A competing noninformative emission cannot produce a nonzero contrast. |
| `lem:private` | `private_proportion` | [Contrast](../lean/OrientedBlocks/Contrast.lean) | The contrast fixes private emissions along each axis up to a common factor. |
| `lem:private` | `identify_inserts` | [Private](../lean/OrientedBlocks/Private.lean) | Normalization recovers both insertion probabilities and the length law. |
| `thm:full` | `full_identification` | [FullInverse](../lean/OrientedBlocks/FullInverse.lean) | Informative letters determine all cycle parameters and emissions. |
| `prop:clocks` | `recover_fraction` | [Clocks](../lean/OrientedBlocks/Clocks.lean) | Shared clocks identify the root fraction and the rate ratio. |
| `prop:clocks` | `free_clocks` | [Clocks](../lean/OrientedBlocks/Clocks.lean) | Branch-specific rates can preserve all block probabilities at every positive placement. |
| `lem:calibrator` | `eigen_calibration` | [Calibrate](../lean/OrientedBlocks/Calibrate.lean) | A normalized centered eigenmode gives a scalar time calibration. |
| `lem:calibrator` | `reset_calibration` | [Calibrate](../lean/OrientedBlocks/Calibrate.lean) | The equal-input channel supplies a valid explicit calibration. |
| `thm:calibration` | `calibrated_identification` | [Calibrate](../lean/OrientedBlocks/Calibrate.lean) | A calibrated pair law determines times, rates, block laws and emissions. |
| `lem:cancel` | `cancel_insertion` | [Kernel](../lean/OrientedBlocks/Kernel.lean) | The cross-ratio cancels private insertions. |
| `lem:ratio` | `equal_survivals` | [Identify](../lean/OrientedBlocks/Identify.lean) | For variable deletion lengths the length law detects equality of survivals. |
| `lem:rigid` | `shift_rigidity` | [Rigidity](../lean/OrientedBlocks/Rigidity.lean) | No nontrivial shift satisfies the full cross-ratio relation. |
| `thm:inverse` | `unequal_identification` | [Identify](../lean/OrientedBlocks/Identify.lean) | Unequal survivals and variable deletion lengths suffice for identification from lengths alone. |
| `thm:inverse` | `unequal_branch_identifiability` | [Identify](../lean/OrientedBlocks/Identify.lean) | The nongeometric regime is a special case of the length inverse. |
| `prop:separated` | `support_separated_identifiability` | [Separate](../lean/OrientedBlocks/Separate.lean) | A support cutoff permits equal survivals and deterministic deletion lengths. |
| `thm:dp` | `phased_from_solution` | [Phases](../lean/OrientedBlocks/Phases.lean) | A renewal solution admits a phased evaluation with arbitrary initial weights. |
| `thm:dp` | `phased_unique` | [Phases](../lean/OrientedBlocks/Phases.lean) | Each phased evaluation is unique by induction on the total prefix length. |
| `thm:dp` | `phased_forward` | [Phases](../lean/OrientedBlocks/Phases.lean) | The geometric-count likelihood is the stopped value of the forward table. |
| `cor:counts` | `directed_phases` | [Events](../lean/OrientedBlocks/Events.lean) | Marked history totals solve a phased recurrence with an explicit input. |
| `thm:estimation` | `compact_estimation` | [Estimation](../lean/OrientedBlocks/Estimation.lean) | Finite minimum-distance fits exist and converge under coordinatewise frequency convergence. |
