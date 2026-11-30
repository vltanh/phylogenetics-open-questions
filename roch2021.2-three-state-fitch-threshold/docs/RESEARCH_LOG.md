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
   The seven-page PDF was rendered and visually inspected.

## Verification and scope

The exact check program verifies 19 symbolic identity families, 4,850 rational
message/channel cases, 198 rational contraction cases and 4,434 independently
enumerated hidden-state assignments, as recorded in `checks/results.json`.
The source contains no implementation admissions or custom axioms. The
independent Challenge intentionally has 21 proof placeholders; Solution has
none. The eight numbered paper statements are mapped in `COVERAGE.md`.

Lean compilation, kernel replay, executed axiom checking, Comparator and
NanoDa were deliberately not run, consistent with the requested uncompiled
draft workflow. The proof is mathematically and source reviewed, not certified
by an executed Lean kernel check.

## Remaining work

The sufficient boundary is not claimed sharp. The equality case and a
below-boundary nonreconstruction proof remain open here. So do unequal edge
weights, general cutsets, larger state spaces, and convergence of the
informative orbit. These would require additional control beyond the local
unstable direction and the invariant region proved in this package.

The work stops at the complete restricted theorem so that the result can be
reviewed and the parallel project can move to other questions. The original
catalogue question retains **Partial** status; the restricted theorem is
**Claimed**. No external submission or acceptance has occurred.
