# Research log and stopping point

## Selection

The initial candidate `roch2021.1` already had a repository attempt (PR #26),
so it was excluded. The parallel audit also excluded the existing
`gascuel2010.3` branch. The untouched `roch2021.2` request was selected only
after the all-ref/history and all-state PR audit. See
[SELECTION_AUDIT.md](SELECTION_AUDIT.md) and
[SOURCE_REVIEW.md](SOURCE_REVIEW.md).

## Development and strengthening

1. The three-state case reduces to five coordinates for the seven possible
   nonempty Fitch sets. The exact channel and all 49 set merges were derived
   independently, with a finite-law bridge to complete trees and uniform tie
   breaking.
2. Solving the blind fixed-point equations gives one nonnegative ratio root
   `2 r^3 + 3 r^2 + r - 2 = 0`. The positive weighted signal multiplier is
   algebraic. A Jacobian calculation alone would have left the actual
   leaf-generated trajectory unresolved, so the result was not stopped there.
3. An invariant region controls the two nonnegative signal coordinates and
   gives a global one-step signal lower bound. The blind ratio enters
   `[1/3,2]` after one step and contracts toward its equilibrium by at most
   `49/50`; a weighted ratio/total error contracts by `99/100`.
4. A `32`-Lipschitz bound for the polynomial map gives a finite-block
   perturbation estimate. When the actual signal is small, the global lower
   bound controls its recent history, so comparison to the uniformly
   attracting blind orbit places its base coordinates near equilibrium.
5. The positive weighted signal then cannot decrease in that small region.
   An explicit elementary scalar barrier gives a strictly positive lower
   bound for every height. This completes the stochastic reconstruction
   statement rather than assuming persistence from local instability.
6. Two independent agents reviewed the completed proof and source. The parent
   independently checked the recurrence, contraction identities, persistence
   bridge and manuscript. Concrete source-level tactic issues were corrected.
   The initial seven-page PDF was rendered and visually inspected.

## Verification and scope

The exact check program verifies 19 symbolic identity families, 4,850 rational
message/channel cases, 198 rational contraction cases and 4,434 independently
enumerated hidden-state assignments, as recorded in `checks/results.json`.
The source contains no implementation admissions or custom axioms. The updated
independent Challenge intentionally has 26 proof placeholders; Solution has
none. The twelve numbered paper statements are mapped in `COVERAGE.md`.

Lean compilation, kernel replay, executed axiom checking, Comparator and
NanoDa were deliberately not run, consistent with the requested uncompiled
draft workflow. The proof is mathematically and source reviewed, not certified
by an executed Lean kernel check.

## Continuation: the linear boundary is not sharp

At the user's request to continue toward closure, the next investigation
considered the missing critical and below-boundary cases. The old draft had
left these open; it had not asserted nonreconstruction there. Exploration
showed the natural proposed converse was false, so that route was abandoned.

The replacement argument supplies a finite rational certificate for every
`theta` in `[19/25,61/80]`. It represents each parameter-dependent region as
`center+slope*s+P*u`, with `|s|<=1` and coordinate bounds on `u`. After
expanding and combining polynomial coefficients, their absolute weighted
sum proves a bound valid for every real point in the region. There are 117
frames: exact leaves, 115 further steps, and an invariant final frame at
height 116. Every transition and every accuracy bound is checked exactly.

The accepted certificate uses only rational literals. Approximate exploratory
coordinates helped locate a useful region but are not hypotheses of any
result. `checks/check_tube.py` independently checked 468 coordinate transition
bounds, 32 inverse identities and 117 accuracy inequalities using fractions.
The generic polynomial soundness proof, stochastic bridge and all-height
induction are included in the uncompiled Lean draft. Exact polynomial root
isolation shows `80/61<kappa<25/19`.

Consequently accuracy is at least 9/20 throughout the certified interval and
at every height. Reconstruction holds for every `theta>=19/25`, or `q>=21/25`,
by combining this with the original sufficient theorem. The old linear
critical equality case is resolved in favor of reconstruction; linear
instability is proved unnecessary at the left endpoint.

## Remaining work and stopping point

The true global threshold, a nonreconstruction theorem below it, unequal
weights, arbitrary cutsets, larger state spaces and convergence of informative
orbits remain open here. The continued work closes the critical case and
supplies a full parameter interval below the old sufficient boundary; it does
not infer a complete phase diagram from numerical experiments.

The parent reviewed the complete continuation proof and exact checker, and
rendered and visually inspected all nine updated PDF pages.

The original catalogue question retains **Partial** status; the restricted
theorems are **Claimed**. Lean compilation and kernel replay remain unexecuted.
No external submission or acceptance has occurred.
