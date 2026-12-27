# Verification scope

Lartillot and Philippe Eq. (8) counts occupied categories. The likelihood uses the profile-specific expected-rate scaling and stationary root frequencies from Eqs. (4)–(6). Green and Richardson's symmetric finite allocation permits empty labels. Their completely occupied conditional law in Section 2.4 has the rising-factorial block weights used in the draft. Miller and Harrison give the total-component mixture partition formula and its predictive recursion. The documented PhyloBayes-MPI v1.8 options use a fixed total component count or a Dirichlet process. [CAT](https://doi.org/10.1093/molbev/msh112) · [Green and Richardson](https://doi.org/10.1111/1467-9469.00242) · [Miller and Harrison](https://doi.org/10.1080/01621459.2016.1255636) · [PhyloBayes-MPI v1.8 manual](https://gensoft.pasteur.fr/docs/phylobayes/mpi-1.8b/pb_mpiManual1.8.pdf#page=20)

The count model represents each partition by assigning each site the least site in its block. `count_recurrence` proves the sum formula by extending such a labelling with either a singleton or a member of an existing block. `direct_occupied_law` proves the requested occupied-degree mass after normalization. `capacity_triangle` and `capacity_one_occupied_positive` give triangular support, positive diagonals, and positive mass of occupancy one. The full probability simplex inversion argument and the model with independent profile vectors are justified in the manuscript.

`extension_weights_sum` verifies the backward recurrence for arbitrary supplied block sizes. `completion_telescopes` identifies the normalized product along a feasible sequence. `accepted_flow_symmetric` and `full_refresh_pointwise` give the acceptance factor symmetry and the pointwise bound for the full-set update. The continuous block kernel, CTMC pruning and posterior minorization are manuscript arguments. The finite checks compare all complement completions in their synthetic fixtures, validate detailed balance with a rational pruning calculation and independently check labelled occupancy, update order, and the reversible two-branch likelihood identity.

From the `lean` directory of the extracted archive, run the following commands.

~~~sh
lake +leanprover/lean4:v4.37.0-rc1 build
lake +leanprover/lean4:v4.37.0-rc1 env lean scripts/Audit.lean
lake +leanprover/lean4:v4.37.0-rc1 comparator --config=palomar/DirectProfileCount/comparator.json
~~~
