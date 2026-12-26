# Draft Lean alignment

The Lean model uses real likelihood weights, finite tree ranks, and labels indexed by genes. Its rising-factorial weight is the collapsed Dirichlet process mass, up to a constant. The definitions represent fixed shared parameters. The manuscript gives the conditional update of shared parameters, mixed-radix tree interpretation, and exact CFN evidence calculation.

- `dirichlet_conditional` states Equation (1) at a positive-mass current configuration.
- `exact_tail_and_cost` states Theorem 1 by summing the geometric series of trials and expected tail calls.
- `complement_rank` is the rank identity in Section 2, with excluded ranks as a finite natural-number set.
- `random_scan_bound` states Theorem 2 using total variation on the finite state space and iterated random-scan Gibbs. It permits bounds on the true extremes of locus likelihoods.
- `hard_cutoff_tv`, `omitted_joint_bound` and `hard_cutoff_separation` state the exact conditioning error, its bound, and the limiting example in Section 4.

Seven proofs are unfinished. Lean compilation and Comparator execution were deferred. Palomar metadata was checked against the v0.4 schema at revision 99c678e569c7c4c0772db297c5ddd5e4c9b6322e with SHA-256 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce.
