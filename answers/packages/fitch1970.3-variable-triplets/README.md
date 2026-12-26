# Double fixations with turnover of variable codons

In an exchangeable model a codon can lose variability after any fixation. A finite recursion gives the mean count differing at exactly two positions and distinguishes it from the count ever hit at two positions. For a known pool and positive retention with some inactive codons, population means at two and three events identify the active size and turnover under uniform redraw. Unequal focal and other retention can defeat identification at every true length.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/fitch1970.3.json) · [Published estimates](../fitch1970.3-double-fixations/README.md)

## Counting rule

The endpoint statistic counts codons with exactly two positions differing from their initial state. A repeat hit may undo a difference. The ever-hit statistic remembers distinct positions touched through the segment. The calculation conditions on an event count or combines possible counts under a specified reporting rule.

## Verification

[Definitions](lean/DoubleHits/Defs.lean) · [Tagged recursion](lean/DoubleHits/Tagged.lean) · [Short segments](lean/DoubleHits/Short.lean) · [Focal response](lean/DoubleHits/Identify.lean) · [Reported lengths](lean/DoubleHits/Conditional.lean) · [Turnover fractions](lean/DoubleHits/Turnover.lean)

The proofs cover finite score recursions, population recovery under uniform redraw, the ambiguity example, conditioning and segment totals. The manuscript derives the triplet and subset multiplicities, gives a construction for the asymmetric masks and discusses observation rules. The empirical estimates are background.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/DoubleHits/Solution.lean). The independent [Challenge](lean/palomar/DoubleHits/Challenge.lean) contains statement placeholders.

Run `python3 -B check.py` with Python 3.10 or later. The [script](check.py) compares labeled histories, histogram distributions and tagged means, checks the inversions and verifies the rounded [numerical tables](results.json) from exact rational calculations.

## Proof map

| Declaration in `DoubleHitsChallenge` | Manuscript or source |
|---|---|
| `changed_law` | Section 1, transition probabilities |
| `seen_law` | Section 1, transition probabilities |
| `reduce_step` | Theorem 1, projection and expectation |
| `tag_total` | Theorem 1, projection and expectation |
| `lag_probability` | Theorem 2, lag probabilities, endpoints and inversion |
| `short_values` | Theorem 2, lag probabilities, endpoints and inversion |
| `recover` | Theorem 2, lag probabilities, endpoints and inversion |
| `fresh` | Sections 2 and 3, boundary cases and short segments |
| `frozen` | Sections 2 and 3, boundary cases and short segments |
| `loss_probability` | Section 1, active loss probability |
| `condition_short` | Sections 2 and 3, boundary cases and short segments |
| `forward` | Section 5, conditioning and block projection |
| `pmf_exists` | Section 5, conditioning and block projection |
| `bin_mean` | Section 5, conditioning and block projection |
| `lump` | Section 5, conditioning and block projection |
| `range_bound` | Section 5, grouped length bounds |
| `segment_zero` | Section 5, independent segment totals |
| `segment_succ` | Section 5, independent segment totals |
| `segment_mean` | Section 5, independent segment totals |
| `average_loss` | Section 6 and the literature note, mixture, survival and static weights |
| `feasible` | Section 6 and the literature note, mixture, survival and static weights |
| `persistence` | Section 6 and the literature note, mixture, survival and static weights |
| `static_ratio` | Section 6 and the literature note, mixture, survival and static weights |
| `static_support` | Section 6 and the literature note, mixture, survival and static weights |
| `projected` | Theorem 3, response projection and ambiguity |
| `suffices_rates` | Theorem 3, response projection and ambiguity |
| `equal_retention` | Theorem 3, response projection and ambiguity |
| `ambiguity` | Theorem 3, response projection and ambiguity |
| `pattern` | Section 3, short segment patterns and inversion |
| `gap_inverse` | Section 3, short segment patterns and inversion |
| `matrix` | Section 5, matrix representation of the full transition |
