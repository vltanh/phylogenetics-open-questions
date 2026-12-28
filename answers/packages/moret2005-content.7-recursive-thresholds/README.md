# Certified threshold schedules for recursive disk covering

This draft answers part of [moret2005-content.7](../../../questions/moret2005-content.7.json). For the chapter's DCM1 decomposition on an exact additive metric, it characterizes the locally topology-preserving thresholds, bounds the number of reachable disks quadratically, and gives polynomial schedules under a leaf cap. Exact signed inversion distances realize the counterexamples to a fixed shrink ratio and to connected proper progress on arbitrary input.

The original implementation uses DCM2 and a two-thirds **cardinality cap** rule. For its clique-separator decomposition, the draft gives a nonmonotone cardinality example with an exact later cover under the same cap. It also gives a polynomial schedule for ordered interval instances. The practical problem still includes noisy or nonadditive distances, arbitrary DCM2 instances, and base-method reconstruction error.

The [TeX](docs/paper.tex) and [PDF](docs/paper.pdf) contain the full arguments. Run `python checks/verify.py` for the finite checks. They compare independent maximal-clique enumeration, reachable-state bounds and schedule recurrences and check both examples and the inversion adjacency argument.

The Lean draft uses the geometric midpoint identity for the ball lemmas and finite weighted unrooted graphs for the quartet threshold and signed circular distance statements. The recurrence is stated for any legal proper disk rule. The DCM2 Lean target covers the size table on the nine groups and the threshold-ratio target covers the final arithmetic. The graph verification of the examples and the running-time argument are in the paper. There are eight unfinished proofs in the library. Lean and Comparator compilation were deferred.

The [standalone Palomar sources](submission.zip) include the immutable dependencies, Challenge, Solution, Comparator configuration, paper and finite checks. See [source review](RESEARCH.md) for the distinction between the two published DCM methods and related work. Bernard M. E. Moret, Jijun Tang and Tandy Warnow posed the question. OpenAI Codex derived and drafted the result under The-Anh Vu-Le's direction.
