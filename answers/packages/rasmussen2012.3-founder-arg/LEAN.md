# Lean targets

The core defines site masks, the within-pool ancestral moves, the uniformized transition with a deterministic routing matrix, endpoint messages, and the nine-state two-site generator. Each slice accepts its uniformized finite stochastic kernel. The manuscript constructs that kernel on the reachable mask states, specifies labelled traceback and component gluing, and proves the process-level reduction to DLCoal.

| Lean declaration | Manuscript statement |
| --- | --- |
| `ancestry_mass_bound` | Section 2, instantaneous carrier-mask mass never increases |
| `kingman_merger_rate` | Theorem 1, pair selection yields the Kingman total merger rate in a pool |
| `next_normalizes` | Theorem 1, the conditional slice probabilities at positive continuation mass normalize |
| `zero_crossover_full_masks` | Theorem 1, no crossovers preserves the common mask and removes one carrier at merger |
| `positive_founder_path` | Theorem 1, a positive path into the founder yields positive continuation mass |
| `conditional_trace_exact` | Theorem 1, the product of conditional steps has the exact conditioned endpoint-path law |
| `truncation_bound` | Proposition 2, terminal mass loss and relative conditional error bound |
| `two_site_marginal_shift` | Proposition 3, the right derivative of the difference of the two conditional CDFs |

Challenge and Solution each contain eight explicit proof holes. Compilation, Comparator and NanoDa are deferred. There are no added axioms. Toolchain and Mathlib dependencies are pinned in the source package.
