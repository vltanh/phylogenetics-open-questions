# Credits and correspondence

István Miklós and Zoltán Toroczkai posed the question and derived the
geometric insertion model. Theodore Harris supplied the classical
branching explosion criterion discussed by David Grey. Azam Imomov
gives the branching-with-immigration transform. Joseph Abate and Ward
Whitt give the discrete Fourier inversion and its alias error.
The-Anh Vu-Le directed the research.
[Miklós and Toroczkai](https://doi.org/10.1007/3-540-44696-6_1) ·
[Grey](https://doi.org/10.2307/1427205) ·
[Imomov](https://www.mathnet.ru/eng/jsfu390) ·
[Abate and Whitt](https://doi.org/10.1016/0167-6377(92)90050-D)

| Manuscript result | Lean coverage |
| --- | --- |
| Equation (2), split into founder-survival and founder-death marks | `marked_law_split`, under summability |
| Theorem 2, first-moment bound on the negative branching field | `finite_mean_field_bound` |
| Equation (6), complex birth-series tail on the sampled disk | `active_series_summable`, `birth_series_tail` |
| Equation (7), Fourier filter, circle, and sample and alias errors | `fourier_root_filter`, `sample_point_norm`, `fourier_sample_error`, `fourier_alias_tail_bound`, `coefficient_error_of_alias` |

The manuscript derives the marked flow from independent family clocks,
the explosion and equilibrium criteria, the nonlinear flow perturbation,
and the generating-function alias identity. The Lean coefficient
enclosure assumes that identity and the sample-wise error bounds.
