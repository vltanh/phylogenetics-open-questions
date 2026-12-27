# Research checkpoint and stopping decisions

Review date: 29 November 2026 (America/Chicago).

## King 2003.2 — Claimed; original question answered

The complete draft proves reconstruction at `τ≥(2+ε)g` for every fixed
`ε>0`, with `O(((2+ε)/ε)an²/τ+n log n)` time and queries.  The new bound
`g(T|C)≤g(T)+2r` controls the center tree.  Exact projection minima determine
all omitted attachments, whose fibers have diameter at most `2r`.  Published
reconstruction subroutines then recover topology and all original lengths.
The one-center augmentation, suppressed attachment vertices, nonintegral
weights, long edges, and tied minima are handled in the proof.

The unit-edge quartet-blob construction has `n=4·2^h`, `g=h+2`, and identical
bounded-oracle tables for different topologies whenever `τ<2g−2`.  Hence no
fixed universal leading coefficient below two is possible.  This is an
all-height proof, supported by finite exact graph checks.

The package's finite checker, mathematical audit and proof sources are
complete at the stated scope.  Lean compilation, kernel and Comparator
acceptance, external peer review and actual Palomar submission have not
occurred.  They must not be inferred from the label “Claimed.”

### Further extensions, intentionally not pursued here

- Whether the exact endpoint `τ=2g` permits subquadratic reconstruction in
  the relevant growing-cutoff regime.
- Closing the additive interval between the obstruction below `2g−2` and
  the sufficient threshold `2g` for quadratic reconstruction.
- A stable version for noisy restricted oracles.  The present coordinate
  grouping and comparisons use exact distances.
- An implementation of the optimized cited subroutines, bit-complexity
  guarantees for a specified numeric representation, and performance tests.

None is needed to answer whether a threshold smaller than `4g` is possible.

## Warnow 2017.12 / QFM — Partial; no proof or counterexample

The catalogue asks whether QFM returns a binary tree `T` when given its
complete true quartet set `Q(T)`.  No matching earlier QFM package or PR was
located in the screened 251-entry inventory.  The primary algorithm read was
Reaz, Bayzid and Rahman (2014), *Accurate Phylogenetic Tree Reconstruction
from Quartets: A Heuristic Approach*, PLOS ONE 9:e104008,
[DOI 10.1371/journal.pone.0104008](https://doi.org/10.1371/journal.pone.0104008),
including its initialization, transfer, rollback and recursive contraction
rules; [author PDF](https://shamsbayzid.github.io/files/QFM-plos-one.pdf).

The independent simulator uses integer score `satisfied−violated`, decreasing
quartet multiplicity for initialization, and random choices within the
specified ties and equivalent quartet orientations.  In a transfer pass,
each eligible free taxon moves at most once; singleton sides are forbidden;
moves maximize gain, then satisfied count, then use random ties.  The earliest
strictly best cumulative-score prefix is retained, and a nonimproving pass
stops.  Recursive dummy contraction retains deferred quartets and sums
duplicate multiplicities.  These conventions matter for any eventual proof
or counterexample.

Completed exact-arithmetic searches were:

- **33,000 top-level runs:** 100 generated labelled binary trees at each
  `n=5,…,15`, with 30 randomized runs per tree.  Every possible bipartition
  score on each sampled tree was evaluated exactly.  No returned split
  violated an input quartet.
- **36,000 recursive runs:** 100 generated trees at each `n=5,…,16`, with
  30 complete randomized recursive runs per tree.  No returned recursive
  split violated its weighted quartet input.  The run stopped during
  `n=17`; no completed-count claim is made for that size.

Nonedge one-move local maxima do occur.  Thus the successful sampled runs
do not establish that every local optimum is a true split.  A proof must
control the entire transfer-and-rollback pass, every legal tie outcome,
reachable initialization, and the weights created by recursive contraction.
A counterexample must meet these same algorithmic requirements; merely
exhibiting a bad one-move local maximum would not suffice.

The simulations implement the published mathematical rules independently;
they are not executions of the original released QFM software.  They sample
trees and tie choices and are not exhaustive.  The scratch record
`QFM_SCREENING.md` and reproducer scripts `qfm_screen.py` and
`qfm_recursive_screen.py` preserve the working details.  No QFM paper,
claimed solution, question directory or PR was created.  The route was
parked to review and finish the stronger King result.

## King 2003.1 — Partial; distinct random-cover question

The earlier route derived deterministic identities for the minimum number
of equal-radius ultrametric balls covering a prescribed number of leaves.
For sorted ball sizes `L_i`, the standard threshold identity for the top-k
sum gives exact finite cover certificates.  A coalescent-point-process
specialization suggested a partial-cover limit from overlapping uncut-window
counts.  The finite identities alone do not settle the source question about
typical tree covers, and their relation to established trimmed-sum and Lorenz
curve results needs a stronger novelty check.

The stochastic theorem, its model hypotheses, nonclock trees and changing
radius regimes were not fully formalized or resolved.  That route remains
a separate research checkpoint, with no claimed paper.  It should not be
confused with the present exact-oracle threshold result.

## Other older routes excluded or deferred

- **Leclerc 1995.3:** the natural coordinatewise optimality statement for
  the MST/2-tree completion follows from Leclerc--Makarenkov's published
  1998 completion inequalities.  Repackaging that consequence was excluded.
- **Leclerc 1995.4:** the nearest-observed-vertex contraction route already
  appears in Choi et al. (2011), with tie issues and vertex-order MST methods
  treated by Kalaghatgi--Lengauer (2017).  No duplicate theorem was pursued.
- **Leclerc 1995.5:** earlier repository PRs already worked on the question;
  it was excluded under the requested prior-work screen.
- **Warnow 1994.3:** the fixed-state perfect-phylogeny screen produced no
  improvement over the known exponential dependence on the state count.
  No new theorem or hardness claim was established.

These are screening records, not additional claims in this paper.  The
current package addresses only `king2003.2`.
