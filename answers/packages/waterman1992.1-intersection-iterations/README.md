# Sharp traversal averages for parametric alignment searches

For integer mismatch and per-symbol indel counts, both intersection searches use logarithmically many score queries at most. With fresh far-end initialization for vertices and continuation for edges, the worst mean over the directed edge or corner incidences of one diagram is $\Theta(\log n)$ for each search on equal-length words. Separate fixed-alphabet families attain the bounds. No distribution on random sequences is assumed.

[Question](../../../questions/waterman1992.1.json) · [Waterman, Eggert and Lander](https://doi.org/10.1073/pnas.89.13.6090) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Credits](docs/CREDITS.md)

## What is averaged

Count each directed cell edge once for finding a vertex and each cell corner once for finding the next line. The vertex example starts a new search from the optimum at the far end of the line. The angular example starts with the optimum on continuing beyond the vertex. In both examples the index of a trial is halved, with a tie going to the lower midpoint. This gives a logarithmic cost on a positive fraction of the calls. The analysis does not give a matching lower bound for cached searches or a mean under a prescribed random sequence law.

## Reproduction

Run `python3 checks/verify.py` to compare exact intersection searches with minimum ratios, including over enumerated local alignments. Run `python3 checks/examples.py` for the word constructions, dynamic programming checks and the long searches in the examples.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [comparator](lean/palomar/ParametricIntersections/comparator.json) checks the solution against the statement templates in the Challenge. The [standalone archive](submission.zip) uses its root as the Lake project directory. Check its [checksum](submission.sha256) and contents with `python3 checks/package.py --check` from the catalogue package root.

## Proof map

Lean models local paths by contiguous substrings. It proves coefficient bounds, endpoint tests, contraction, determinant spacing and the far-end query bounds. For the lower examples it verifies block attainability, the loss and separation inequalities given the span and count hypotheses, trial identities, halving and the cost inequality for a subset of calls. The paper derives the geometric charts, path decomposition and planar incidence estimates and connects these results to the traversal.

The [definitions](lean/ParametricIntersections/Defs.lean) include the path grammar, score forms and trial rules. The public names below belong to `ParametricIntersectionsChallenge`.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `contraction` | [Newton](lean/ParametricIntersections/Newton.lean) | Lemma 1, integer runs |
| `general_bound` | [Newton](lean/ParametricIntersections/Newton.lean) | Lemma 1, integer runs |
| `integer_run_bound` | [Newton](lean/ParametricIntersections/Newton.lean) | Lemma 1, integer runs |
| `spaced_run` | [Newton](lean/ParametricIntersections/Newton.lean) | Theorem 4, determinant argument |
| `local_size` | [Counts](lean/ParametricIntersections/Counts.lean) | Section 1, local alignments |
| `ray_run_bound` | [Bounds](lean/ParametricIntersections/Bounds.lean) | Sections 3 and 4, general upper bounds |
| `angle_run_bound` | [Bounds](lean/ParametricIntersections/Bounds.lean) | Sections 3 and 4, general upper bounds |
| `ray_identity` | [Endpoints](lean/ParametricIntersections/Endpoints.lean) | Sections 3 and 4, endpoint conditions |
| `ray_endpoint` | [Endpoints](lean/ParametricIntersections/Endpoints.lean) | Sections 3 and 4, endpoint conditions |
| `ray_without_competitor` | [Endpoints](lean/ParametricIntersections/Endpoints.lean) | Sections 3 and 4, endpoint conditions |
| `angle_endpoint` | [Endpoints](lean/ParametricIntersections/Endpoints.lean) | Sections 3 and 4, endpoint conditions |
| `far_ray` | [Spacing](lean/ParametricIntersections/Spacing.lean) | Theorem 4, far-end counts |
| `far_angle` | [Spacing](lean/ParametricIntersections/Spacing.lean) | Theorem 4, far-end counts |
| `attained` | [Blocks](lean/ParametricIntersections/Blocks.lean) | Lemma 5, attaining the score |
| `block_upper` | [Loss](lean/ParametricIntersections/Loss.lean) | Lemma 5, score inequalities |
| `separated` | [Loss](lean/ParametricIntersections/Loss.lean) | Lemma 5, score inequalities |
| `sentinel` | [Loss](lean/ParametricIntersections/Loss.lean) | Lemma 5, score inequalities |
| `wrong_code` | [Loss](lean/ParametricIntersections/Loss.lean) | Lemma 5, score inequalities |
| `midpoint` | [Halving](lean/ParametricIntersections/Halving.lean) | Lemma 6, maximizing trial |
| `halving_length` | [Halving](lean/ParametricIntersections/Halving.lean) | Lemma 6, positive trial count |
| `strip_trial` | [Halving](lean/ParametricIntersections/Halving.lean) | Theorem 7, long calls |
| `strip_back` | [Halving](lean/ParametricIntersections/Halving.lean) | Theorem 7, long calls |
| `fan_trial` | [Halving](lean/ParametricIntersections/Halving.lean) | Theorem 7, long calls |
| `fan_start` | [Halving](lean/ParametricIntersections/Halving.lean) | Theorem 7, long calls |
| `cost_sum` | [Halving](lean/ParametricIntersections/Halving.lean) | Theorem 7, long calls |
| `inward` | [Main](lean/ParametricIntersections/Main.lean) | Lemma 6, inward choices |
| `exact_run` | [Main](lean/ParametricIntersections/Main.lean) | Lemma 6, inward choices |
| `far_queries` | [Main](lean/ParametricIntersections/Main.lean) | Theorem 4, query count |
