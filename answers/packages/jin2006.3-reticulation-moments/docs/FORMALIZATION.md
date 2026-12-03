# Draft Lean alignment

Each variable takes values in the real unit interval. Each site has a finite scope, with one Boolean switch per member. The draft uses real integration against probability measures and finite site and switching alphabets. `ProductMoments` expresses the factorization of monomial expectations supplied by independence. `FullSupport` requires positive measure on nonempty open sets in the relative topology. `hasLeftInverse` is the full-column-rank assumption on the emission matrix in equivalent left-inverse form.

- `rectangular_moments_suffice` and `rectangular_moments_recover` state both directions of Theorem 1, with normalized emissions and left inverses in the recovery direction.
- `fresh_draws_equal_means` states the all-fresh case of Corollary 2.
- `gaussian_grid_exists` and `joint_atom_lower_bound` state the upper and lower assertions of Theorem 3. The atomic lower bound directly assumes full support on the cube, which holds for the product of the full-support marginals used in the theorem.
- `two_site_tv` states the total-variation identity of Eq. (3).
- `eliminate_one` states the exact finite contraction step underlying Section 4. The width analysis is in the manuscript.

Seven proof bodies remain unfinished. Lean compilation and Comparator execution were deferred. The Palomar v0.4 metadata is checked against schema revision 99c678e569c7c4c0772db297c5ddd5e4c9b6322e with SHA-256 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce.
