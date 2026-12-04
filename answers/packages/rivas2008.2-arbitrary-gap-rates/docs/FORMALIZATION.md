# Formalization status

The Lean definitions mirror the paper's kernels. `wordProbability` and `treeProbability` take the supremum of the corresponding finite killed uniformization sums. `History.alignment` uses the global identity ordering of Section 4. The source lists ten unfinished theorem bodies. Both Palomar modules share the definitions and have matching declarations.

| Paper | Declaration | Proof still needed |
| --- | --- | --- |
| 1 | `endpoint_markov` | Prove stochasticity of the matrix exponential, geometric normalization and concatenated mass. |
| 1 | `endpoint_semigroup_iff` | Formalize second- and third-order differences and both sufficiency arguments. |
| 1 example | `unit_alphabet_defect` | Compute the two-state exponential and sum the one-letter geometric series. |
| 2 | `word_markov_semigroup` | Couple capped paths to a Yule process and pass consistency and normalization to the unrestricted word law. |
| 2–3 | `family_factorization` | Couple independent genealogical families with the edit process. |
| 3 | `family_ode` | Derive and differentiate the finite-time first-event integral formulas. |
| 3 | `marked_factorization` | Verify the augmented alphabet, birth law and tag preservation. |
| 3 | `convolution_local` | Show that prefixes and suffixes at every split are substrings. |
| 4 | `tree_normalized` | Align the probability-one tree trace and its ordered tip output, then sum over outputs. |
| 4 | `finite_tree_certificate` | Prove the boundary-crossing bound and the uniformization proposal-count bound. |

The pinned imports, static declaration matching, paper and independent arithmetic checker were checked. Lean elaboration, proof checking and Comparator execution are deferred. The manuscript proves the process properties directly. The Lean objectives express them in terms of finite-history sums and their suprema. The complexity count is a manuscript argument.
