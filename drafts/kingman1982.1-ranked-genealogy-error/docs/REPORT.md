# Formalization and checks

The paper’s new comparison uses a homogeneous partition law on the current lineages. Exchangeability makes every recorded binary pair equally likely at a given stage. The formalization represents a full binary genealogy by its successive pair choices, indexed in a deterministic order on the currently available pairs, and its stage durations minus one. It aggregates all histories with a nonbinary event into one atom. Their combined mass contributes identically to the total variation distance, since the comparator gives each such history mass zero.

| Manuscript | Compared targets | Scope |
| --- | --- | --- |
| Published fixed-sample criterion, section 1 | `three_jump` | Exact triple fraction at the first jump and inversion. The full historical Cannings convergence theorem is cited as literature. |
| Theorem 1 | `zero_wait`, `path_domination`, `domination_iff`, `timed_overlap`, `ranked_distance`, `floor_iff`, `zero_binary`, `affinity_product`, `box_bound` | Full timed path mass, shape distance, necessity and sufficiency of pointwise domination, degeneracy, Hellinger affinity and rational tail interval |
| Theorem 2 | `wfNo_succ`, `wf_pair`, `wf_sandwich`, `wf_valid`, `wf_exact`, `wf_optimal` | Wright–Fisher probabilities, two-lineage matching, finite-`N` rate comparison, exact distance and optimality |
| Theorem 3 | `wf_critical`, `wf_supercritical` | Finite cubic-root ratio including zero, and ratio tending to infinity |

The seven direct proof holes are in `timed_overlap`, `floor_iff`, `affinity_product`, `box_bound`, `wf_optimal`, `wf_critical` and `wf_supercritical`. Other proof drafts include explicit geometric pairing for the Wright–Fisher inequality, stagewise likelihood domination, and the reduction from finite timed total variation to the shape-only error. The independent Challenge, Solution and implementation share all 18 statement signatures. Lean elaboration, kernel checks and Comparator execution are pending.

The exact tests enumerate every labelled parent choice for two through six parents and every admissible sample size. They check 1,225 stage inequalities up to population size fifty, three explicitly truncated binary genealogy laws with geometric tails, general floor and nonfloor examples, and three independently summed Hellinger affinities. The manuscript’s limiting proof uses a uniform Stirling-number bound. Its finite examples supplement the proof. [Checks](../checks/verify.py)
