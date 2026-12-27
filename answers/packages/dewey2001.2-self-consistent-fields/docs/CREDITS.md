# Credits and correspondence

T. Gregory Dewey posed the question and proposed the arithmetic profile field.
Dan Gusfield supplied the center-star construction for metric optimization.
Chuong B. Do and colleagues and Usman Roshan and Dennis R. Livesay contributed
posterior consistency alignment. Akira R. Kinjo developed the self-consistent
alignment lattice gas. Martin J. Wainwright and Michael I. Jordan give the
variational product-coordinate update. The-Anh Vu-Le directed the research.
[Dewey](https://doi.org/10.1089/106652701300312931) ·
[Gusfield](https://doi.org/10.1007/BF02460299) ·
[ProbCons](https://doi.org/10.1101/gr.2821705) ·
[Probalign](https://doi.org/10.1093/bioinformatics/btl472) ·
[Kinjo](https://doi.org/10.2142/biophysico.13.0_45) ·
[Variational methods](https://doi.org/10.1561/2200000001)

The Lean model uses finite column paths, projected maximal gap runs and indexed
residues at center sites. The proofs use the probability laws on those paths.

| Manuscript result | Lean declaration |
| --- | --- |
| Theorem 1, perturbation of a bounded expectation | `expected_score_change` |
| Theorem 1, change of a logarithmic field and its oscillation | `log_field_change`, `log_field_change_oscillation` |
| Theorem 1, gain of the one-row variational contribution | `logarithmic_row_gain` |
| Theorem 2, perturbation of one arithmetic profile slot | `arithmetic_slot_change` |

The manuscript gives the coordinate decomposition of the full objective,
canonical lift, grid calculation, normalized update and fixed-point bounds,
and full partition enclosure.
