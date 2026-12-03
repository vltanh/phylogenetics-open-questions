# Manuscript and Lean statement map

| Manuscript | Declaration in QuartetWERNChallenge | Unfinished proof |
| --- | --- | --- |
| Lemma 1, one effective cycle | switchLocal | Show that tree paths and sectors factor the quartet through at most one cycle. |
| Lemma 1, three global switchings | threeSwitches | Use the local choice to realize each displayed quartet using a constant switch function. |
| Theorem 2, anchored order | anchoredOrder | Construct the outerplane order of the cactus and use the separation of within-pair paths. |
| Theorem 2, anchor realization | anchoredSaturation | Construct the single rooted gall on the cyclic order and check its three switches. |
| Theorem 2, reduction value | betweenPairScore | Use uniqueness of the middle among three distinct ranked taxa. |
| Theorem 3, uniform support count | templateCount | Expand the six residue classes of the finite binomial inequality. |
| Theorem 3, approximation | templateBound | Build the weighted template and average its scores over relabelings. |
| Theorem 4, gain identity | additiveGains | Apply locality to the restricted switch families and sum the per-quartet contributions. |

The draft uses increasing vertex indices for the genetic tree, root
index zero, and each cycle's endpoint pair and genetic path. Its
validity predicate requires incomparable bottom vertices, disjoint
cycle paths and six cycle vertices after root suppression. Quartet
display requires an edge split within one of the three-choice global
switchings. The model uses lists of weighted quartets to allow arbitrary
weights and multiplicities.

The complexity-class reductions, enumeration and scoring time bounds,
efficient conditional-expectation implementation, and optimization DP
for fixed-base path packing are stated and justified in the paper.
The draft formalizes mathematical identities supporting those results.
Eight library proofs remain open, with eight intentional Challenge
holes. Lean elaboration, kernel checks, and Comparator were deferred.
