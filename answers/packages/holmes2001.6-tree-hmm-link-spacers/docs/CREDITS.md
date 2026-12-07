# Credits and Lean correspondence

Ian Holmes and William J. Bruno formulated the fusion question. Graeme Mitchison and Richard Durbin supplied the evolutionary two-track model. Jeffrey Thorne, Hirohisa Kishino and Joseph Felsenstein developed TKF91. Jotun Hein, Jens Ledet Jensen and Christian N. S. Pedersen derived its leaf-emitting tree recursion. Rahul Satija, Lior Pachter and Jotun Hein developed SAPF. Rahul Satija and coauthors developed BigFoot. The-Anh Vu-Le directed the catalogue work.

The finite-edge TKF91 definitions adapt the Apache-2.0 source in the [fast-flank package revision](https://github.com/vltanh/phylogenetics-open-questions/commit/39482fe6bed2434168a97ae635dd5b6b52491853).

| Manuscript component | Lean declaration in `TreeHMMSpacersChallenge` |
| --- | --- |
| Empty spacers at zero birth rate | `noSpacerBirths` |
| Tree leaf law with an empty scaffold | `zeroScaffold` |
| Product of the signal and residue pruning likelihoods | `scaffoldFactor` |
| Unique solution of the finite silent continuation equation when transition powers vanish | `silent_solution_exists_unique` |
| Quadratic form of a self-adjoint step compressed by an orthogonal projection | `projection_compression` |
| Exact gap for the finite reversible signal example | `two_site_compression_gap` |

The manuscript treats normalized and reversible kernels for the full augmented process, nonexplosion, construction and time bounds for the multi-output likelihood and class posterior machine, and the small-time obstruction with positive spacer rates.
