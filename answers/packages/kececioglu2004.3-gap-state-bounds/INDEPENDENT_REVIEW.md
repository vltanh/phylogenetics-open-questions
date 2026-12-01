# Final mathematical and source review

**Reviewer:** OpenAI research agent `/root/projection_audit`.

**Date:** 2026-11-29 (America/Chicago).

**Scope:** Fresh review of `docs/paper.tex` against the final `Window.lean`, `Moments.lean`, and `Assembly.lean`, together with the deterministic counting bridge and executable reports. The reviewer previously contributed to `Defs.lean`, `Counting.lean`, `verify_shapes.py`, and the literature audit; the review of those contributions is not an independent authorship check. The probability construction and final assembly were written by other agents.

**Outcome:** No mathematical error, omitted sentinel case, or hidden row-independence assumption was found. The finite statements and explicit polynomial moment certificate match the stated model. This is a source-reviewed, uncompiled draft, not a kernel-verified proof or a human referee report.

## Deterministic statements

- The positive last-letter positions, rather than all original columns, determine the two ordered chains of nonempty row blocks. Every literal merge produces a trace on those chains. Conversely, unmarked columns can be consumed separately before the required anchor steps, so every trace is realizable. This remains valid with null columns.
- Decoration is lossless because the nonempty left/right sides recover each trace symbol. Rows that have never contained a letter form one fixed initial block across both profiles. That block contributes no movable anchor or additional Delannoy coordinate. The formal definitions and `card_full_mask_row_shapes` preserve this convention.
- The recent-window bound counts at most `L` recent positive anchors and charges each older positive anchor to a different missing row. It includes never-seen rows in the missing set and does not count their common zero index as an anchor.
- The gap bound needs only the trailing gap after each nonempty row's final letter. The interval of possible positive indices contains at most `G+1` values, including when the prefix is shorter than `G`. Empty rows remain in the fixed sentinel block. The staircase construction has one distinct positive last-letter position per column, no all-gap columns, and maximum gap run `G`, proving the sharp cap for every pair of budgets.
- The general majorant `D(r,s) ≤ x^r*y^s` follows exactly from `x+y+1 ≤ x*y`; the manuscript's symmetric choices satisfy that condition. No source's printed asymptotic Delannoy estimate is needed.

## Probability and polynomial bounds

`Moments.lean` constructs the Bernoulli column weights, removes the all-gap atom, normalizes explicitly, and forms finite products across columns. For a subset of `j` rows the one-column joint gap probability is exactly

\[
\frac{q^j-q^k}{1-q^k}\le q^j.
\]

The denominator is positive for `k>0` and `0≤q<1`. The argument does **not** assume independent row indicators after conditioning. Joint missing events are raised to the window length using independence of columns; the subset expansion then bounds the moment without requiring independence of individual missing-row events. The empty subset, an empty prefix, a zero-length window, `q=0`, and base `b=1` are included.

The formal `lastColumn` is computed from actual finite gap-column arrays, and `lastColumn_le_iff` connects it to the missing-row event for a literal suffix. `random_anchor_moment` therefore supplies the deterministic window hypothesis internally. It does not assume an unproved anchor-count or probability estimate.

`random_shape_moment` uses an explicit product of the two profile laws. Their independence is a stated model assumption. Raising the Delannoy majorant to any natural power and factoring this product expectation gives exactly the manuscript's two-factor bound. Natural power zero is also valid. For retained counts, the only additional hypothesis is the explicit pointwise inequality that pruning removes states; no claim about the distribution of dominance survivors is supplied by that hypothesis.

The uniform-prefix argument handles short prefixes separately: when the certified window would exceed the prefix length, the deterministic inequality `r≤N` replaces the window estimate. Thus there is no unjustified use of a length-`L` suffix when `L>N`.

The explicit polynomial assembly is correct. Given `q^h≤1/2` and `k≤2^t≤2k`,

\[
kq^{ht}\le1,\qquad
(3^p)^{ht}\le(4^p)^{ht}=(2^t)^{2hp}\le(2k)^{2hp}.
\]

For the second profile use the analogous integers `g,u`. This yields the exact theorem `random_shape_moment_polynomial`:

\[
\mathbb E[Z^p]\le
(2k)^{2hp}(2l)^{2gp}\exp\!\bigl(2(3^p-1)\bigr),
\]

uniformly in both prefix lengths. The natural exponents are fixed when the two gap probabilities and moment order are fixed. The formal theorem takes the finite dyadic certificates as explicit hypotheses; the manuscript's selection of those certificates is elementary arithmetic. The result does not imply a constant expected pruned list as row counts grow.

## Source interpretation and boundaries

The source audit checked Kececioglu–Starrett's [2004 paper](https://www2.cs.arizona.edu/~kece/Research/papers/KS04.pdf), including the shape definition, generator description and ceiling discussion, and Starrett's [2008 dissertation](https://www2.cs.arizona.edu/~kece/papers/KS03.pdf). The latter's filename is not its publication date. The fixed relative order/content of within-profile blocks is acknowledged prior work; the manuscript does not present that observation as an invented state representation.

The published generator specifies actual spacer and startup densities, equal gap counts per row, and gap lengths differing by at most one. At the stated `35%/10%` settings, its description implies runs of lengths three and four, hence the deterministic raw cap `D(5,5)=1683`. The manuscript correctly conditions this conclusion on the published description. Historical generator code was not inspected or executed, and no empirical dominance-pruning reproduction is claimed. Average gap density by itself would not justify this maximum-run conclusion.

The step from state moments to operation budgets concerns the existing finite-arithmetic dynamic program; it is not a formal source-to-program refinement. Independence between different grid cells is unnecessary for summing their expectations. Quadratic budgets can use second moments and elementary inequalities for the bounded number of predecessor lists. Scoring bit complexity and implementation constants are outside the formal theorem.

## Executable evidence

Fresh invocations passed:

- `python3 checks/verify_shapes.py`: 8,256 profile pairs and 364,480 literal merges; 6 explicit sentinel cases; 3,408 prefix gap caps; 9,200 window bounds; 36 sharp gap-budget pairs with another 24,306 literal merges.
- `python3 checks/moment_verify.py`: 144 normalized finite-window laws; 3,024 exact joint tails; 576 subset expansions and moment inequalities; 17,028 last-column/window bridges; 640 dyadic certificates.
- `python3 checks/bounds.py checks/staircase.fasta checks/staircase.fasta`: exactly matches `checks/example-bounds.json`, with 36 cells, maximum raw count 1,683, total raw count 4,494, and sum of squared raw counts 4,019,820. The report counts possible raw states rather than measured execution time.

These are finite implementation checks, not proofs for unrestricted inputs. No Lean compiler, elaborator, kernel replay, Comparator, NanoDa, or executed axiom audit was used. Final standalone submission interfaces and metadata are outside this mathematical review. The catalogue status should remain **Partial** because the actual pruned distribution and experimental threshold are not settled.

*Signed: `/root/projection_audit`, AI mathematical-review agent.*
