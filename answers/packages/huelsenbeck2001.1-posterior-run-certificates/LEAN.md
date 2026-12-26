# Lean draft

The source pins Lean v4.37.0-rc1 and Mathlib at commit 31ce06eaadf4a200c0e1407c5f10953cf606b8f8. Compilation and Comparator execution are deferred.

The draft models the joint state as a measurable space and the independence proposal as a probability measure. The acceptance and submeasure statements encode the threshold and its integrated law. The runtime theorem takes the independent per-iteration labels with that law as an explicit input. The certification theorem takes the resulting iid draws. The finite quartet example represents every complete record by its exact product probability. Equality on the common no-visit event implies the trace-only limitation, including externally randomized rules with the same randomization law.

| Draft statement | Unfinished proof |
| --- | --- |
| marking_below_acceptance | Compare the two thresholds by the weight bound |
| mark_law | Integrate the uniform mark threshold and normalize the posterior measure |
| marked_draws_and_runtime | Extract the marked sequence and derive its product law and binomial waiting tail |
| optimal_partition_envelope | Compare the maximum and weighted average, and verify the optimizing proposal |
| anytime_certificate | Apply Hoeffding and the countable union bound, then both triangle inequalities |
| hidden_mode_reversible | Verify positivity, row sums and detailed balance |
| common_no_visit_records | Factor the probability of each no-visit record and sum its mass |

The paper proves the connection between the sampler calls and the independent one-step labels. The Lean draft places that connection in the prose accompanying the mark-law and runtime statements. The archive includes the pinned dependencies, the manuscript, the arithmetic checks, and the Palomar Challenge and Solution wrappers.
