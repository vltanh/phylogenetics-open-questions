# Quartet-consensus extension: exploratory checkpoint

Question: `lafond2019.1`, from Lafond–Scornavacca, *On the Weighted Quartet
Consensus problem*, [journal version](https://doi.org/10.1016/j.tcs.2018.10.005),
[open conference version](https://doi.org/10.4230/LIPIcs.CPM.2017.28).

**This is a research checkpoint, not a completed paper/Lean/Palomar package.**
The catalogue remains unchanged. Three older questions received the main
formalization effort in this batch. The construction below has exact finite
checks and a mathematical proof route; an independent proof review and a complete
Lean development remain outstanding.

## Candidate strengthening

For every `n >= 5`, construct a multiset of actual binary trees on the same n
taxa with a unique quartet-consensus optimum, such that on **every** four-set
the optimum chooses the strictly second-most frequent quartet. The input can
have full support on all binary topologies. The published five-taxon phenomenon
and its motivation are credited to Lafond–Scornavacca; the extension below is a
new candidate construction, not a verified priority claim.

## Local frequency isolation

On rooted leaves a,b,c,d, take the following signed profile:

| Positive trees | Negative trees |
| --- | --- |
| `(a,(b,(c,d)))` | `((a,b),(c,d))` |
| `(((a,b),c),d)` | `((a,(b,c)),d)` |
| `(((a,b),d),c)` | `((a,(b,d)),c)` |

Its total mass is zero, as are all rooted-triple marginals. Its unrooted
quartet effect, in the order ab|cd, ac|bd, ad|bc, is `(2,-1,-1)`.
Graft each rooted tree as a pendant subtree onto the same outside tree.
Quartets with three inside leaves cancel by the rooted-triple identity;
those with at most two inside leaves cancel by zero total mass. Thus only
the selected four-set changes. Relabeling supplies all three effects
`3 e_j - (1,1,1)`.

Consequently any integer array v with zero sum on each four-set can be
realized up to a positive factor as signed tree-frequency deviations: use
the jth gadget with coefficient v_j, giving effect 3v. Add sufficiently many
copies of **every** binary topology to remove negative multiplicities.
This baseline gives equal frequencies to the three resolutions of every
four-set by label symmetry. Adding one further copy of each topology gives
full support. This argument does not promise a polynomial-size explicit
profile.

## Global score construction

Order the taxa `0,...,n-1`; let T be the caterpillar that displays ab|cd
whenever a<b<c<d. On five ordered leaves, enumerate four-sets in lexicographic
order. Resolution 0 is the adjacent pairing; resolutions 1 and 2 are the two
other pairings in lexicographic order. Forbid resolutions `(1,2,1,1,2)`.
Assign score 0 to resolution 0, score -5 to the forbidden alternative, and
score 1 to the remaining alternative. Inspection of all 15 five-taxon
topologies shows that T is the unique score maximizer.

Apply this gadget to the blocks `{0,i,i+1,i+2,i+3}`, for `1 <= i <= n-4`.
Adjacent blocks share one four-set; its forbidden resolutions agree
(positions 3 and 0 both forbid resolution 1). Nonadjacent blocks share at
most three taxa. Summing the scores therefore leaves T strictly in the
middle on every covered four-set.

Every global maximizer must realize the designated topology on each block.
Rooting at taxon 0 yields all consecutive rooted triples
`(i+1,i+2)|i`, which force the rooted caterpillar: the successive least-common-
ancestor clusters form a strictly nested chain of all internal vertices.
This is the main general-tree argument still to mechanize and independently
review.

Multiply the covered scores by `M = binomial(n,4)+1`. On each uncovered
four-set give the three resolutions scores `(0,1,-1)`. Any competing tree
loses at least M on covered sets and gains at most the number of uncovered
sets, so T remains the unique optimum. Every four-set now has three distinct
scores, with T selecting the middle one. Center each score triple by
`v_j = 3 w_j - sum(w)`, then apply frequency isolation. Centering, scaling,
and adding the common uniform baseline preserve both the optimizer and
the ranks of the three frequencies.

## Exact finite evidence

Run `python check.py` (Python standard library only). It enumerates literal
rooted binary trees with one fixed outgroup, evaluates quartets by pruning,
and checks the score construction on every unrooted binary topology for
n=5,6,7,8. For n=5,6,7 it also constructs the actual full-support multiset
and checks every quartet-frequency identity, rather than only using an
arbitrary weighted-quartet table.

| n | Candidate trees | Unscaled score gap | Input multiset size |
| --- | ---: | ---: | ---: |
| 5 | 15 | 12 | 3,255 |
| 6 | 105 | 31 | 37,380 |
| 7 | 945 | 70 | 749,385 |
| 8 | 10,395 | 139 | not constructed |

The score gap is for the final weighted construction before conversion into
actual frequency counts. Enumeration is evidence at these sizes; it is not
a proof for arbitrary n. The remaining work is to formalize the grafting
and caterpillar-forcing arguments, check the arbitrary-size theorem
independently, complete the novelty audit, and then prepare the requested
matching manuscript/Lean/Palomar package.
