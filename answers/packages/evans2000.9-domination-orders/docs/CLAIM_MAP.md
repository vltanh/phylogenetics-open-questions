# Formal scope

| Manuscript claim | Lean declaration and scope |
| --- | --- |
| Lemma 1, a kernel cannot increase a posterior hinge | `TreeDomination.blackwell_hinge_monotone` proves the necessary inequality for an arbitrary finite kernel. |
| Theorem 2, path-event comparison | `TreeDomination.no_hit_moment_bound` proves the moment inequality for finite nonnegative weights. |
| Theorem 2, posterior crossings | `TreeDomination.hinge_crossing_formula` proves the difference of the displayed hinge expressions and the strict order of the support maxima at all interior rates. |
| Theorem 2, channel comparison at correlation \(1/2\) | `TreeDomination.first_posterior_incomparable` rules out both kernels between the exact posterior-class count rows. |
| Theorem 3, mixed-depth converse | `TreeDomination.short_arm_garbling` proves the common-rate kernel for the product of binary symmetric channels, and `TreeDomination.short_arm_path_witness` proves the strict inequality between the fair-bit hit probabilities. |
| Theorem 3, equal-depth converse at correlation \(1/2\) | `TreeDomination.equal_depth_posterior_kernel` verifies an exact kernel for the posterior-class count rows, and `TreeDomination.equal_depth_path_witness` proves the strict inequality between the rational no-hit probabilities. |

The count rows are defined from child-family counts and weighted by their likelihoods within each signed posterior class. Lean checks the exact rows and the stochastic matrix identities over the rationals and casts the resulting comparison to the reals. The independent executable sums over hidden spins directly and checks the corresponding garbling for individual leaf-sign configurations.

The manuscript proves the reduction from general labelled path events to the moment comparison, the likelihood and posterior reductions from tree experiments, the sufficient direction of the hinge criterion, and the shared stringy-tree comparison by the cited results. The all-rate hinge identity in Lean takes the manuscript's closed expressions as input.
