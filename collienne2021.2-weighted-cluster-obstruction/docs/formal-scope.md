# Paper and Lean correspondence

**Proof status: source-reviewed, uncompiled draft.** No kernel or runtime axiom audit
is reported. The standalone Challenge imports only Mathlib and repeats all shared
definitions byte for byte. The Solution imports the proof library and never the
Challenge. Sixteen statement headers agree exactly in both environments and with
the corresponding library declarations.

## Representation fidelity

`Hierarchy N = Fin N -> Set Nat` gives the clade of each internal rank. Taxa are
`0,...,N`; mathematical rank `r` is Lean index `r-1`. `Valid` requires:

- each clade lies in the taxon set and contains two distinct taxa;
- clades are distinct;
- at increasing ranks, clades are nested in the increasing direction or disjoint;
- the last clade is the full taxon set.

There are `N` internal clades on `N+1` taxa. Adding singleton leaves and taking
minimal-inclusion parent edges gives a binary tree: internal outdegrees are at
least two and their total is exactly `2N`. The paper explains this standard
representation equivalence. No unrelated state encoding is substituted for the
tree question.

`NNIEdge` retains every ranked clade except one; both changed clades have the same
next-ranked parent. Deleting the changed clade contracts the consecutive-rank edge
and leaves the same unresolved hierarchy, precisely the source-paper definition.
`RankEdge` swaps disjoint clades at consecutive ranks. Each edge carries validity
proofs for both endpoints. Moves are reversible by these definitions.

`Walk allow T U a b` records a finite path with exact counts `a,b`; `allow` applies
to every vertex. `Contains cherry` therefore means preservation throughout. No
shortest-path theorem is assumed. The lower bounds hold on all such paths.

## Numbered statements

| Paper | Library declaration(s) | What is proved |
| --- | --- | --- |
| Lemma 1 | `valid_P`, `valid_Q`, `valid_H`, `valid_I`, `contains_P`, `contains_Q` | All displayed arbitrary-size states are actual valid ranked hierarchies; preserving states contain the literal cherry `{0,1}` |
| Lemma 2 | `preserving_walk` | Exactly `k` rank moves and `k` NNIs, with the cherry at every vertex |
| Lemma 3 | `shortcut_walk` | Exactly `2k+2` NNIs and zero rank moves |
| Lemma 4 | `preserving_counts`, `preserving_lower`, `preserving_exact` | Universal count lower bounds and the attained preserving minimum, for every nonnegative real weight |
| Theorem 5 | `obstruction_of_gap`, `high_weight_cluster_failure` | Strict failure at `k(rho-1)>2` and existence for every real `rho>1` |
| Corollary 6 | `additive_gap`, `arbitrarily_large_gap`, `ratio_bound` | Finite-size bounds and arbitrary prescribed additive loss |

The `Valid`/NNI/rank definitions and the interval formulas in `Defs.lean` are copied
verbatim into the independent Challenge. Family legality is proved in
`Families.lean`; each step and inductive walk is built in `Moves.lean`.
`Bounds.lean` proves per-move changes of two potentials and telescopes them along
arbitrary walks. `Main.lean` proves the real-weight comparisons and Archimedean
existence results.

## Deliberate limits

- The unrestricted distance is bounded above by the explicit shortcut; no formula
  for it is assumed or claimed.
- The ordinary graph shortest-path phrasing follows from the finite positive-weight
  graph interpretation. The formal obstruction uses the stronger direct statement:
  a concrete unrestricted walk is strictly cheaper than every preserving walk.
- No closure is claimed for `0<rho<1`, shortest-path hardness, minimal witness taxon
  count, or any different rearrangement metric.
- The final ratio observation is an elementary interpretation of the exact
  `ratio_bound`; the development does not introduce a separate analytic limit API.
- Source/header checks, direct mathematical review, and exact Python checks do not
  establish Lean elaboration. Compilation and the enforcing axiom audit are the
  next formal validation stages.
