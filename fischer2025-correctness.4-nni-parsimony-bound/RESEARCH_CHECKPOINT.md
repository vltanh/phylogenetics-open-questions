# Candidate route to sharp global cumulative uniqueness

**Status:** a proposed mathematical proof, kept outside the paper's claimed
formal results and outside the Palomar target list. The concrete graph lemmas
below have not been formalized in Lean. The independent checks are finite
evidence, not a proof for arbitrary trees. This checkpoint records the route so
that further work can resume without repeating the search.

## Candidate statement

For binary phylogenetic trees on the same `n` labelled taxa and `k ≥ 1`, the
complete cumulative alignment `A≤k(T)` determines `T` whenever `n ≥ 2k+5`.
Combined with the paper's global gap and tie theorem, this would imply unique
global maximum-parsimony recovery at that bound. The NNI tie family in the
paper, with incident sizes `(2,2,2,2k−2)`, makes the uniform threshold sharp for
`k ≥ 2`: it has `n=2k+4` and, by the proved equality criterion, identical
cumulative alignments on two distinct trees.

## 1. Recognizing cherries from a cumulative alignment

Proposed lemma: if `n ≥ 2k+3` and `k ≥ 1`, a pair `{a,b}` is a cherry precisely
when every binary character with exactly `k+1` ones, including `a` and `b`,
belongs to `A≤k(T)`.

The forward direction uses the edge above the cherry to explain both its ones
with one change, and at most `k−1` pendant changes for the other ones.

For the converse choose an internal edge `e` on the path from the noncherry
pair `a` to `b`. Each side of `e` has at least two leaves. On each side with an
odd leaf count, discard one leaf other than `a,b`; such an odd side has at
least three leaves. Call the remaining even leaf set `Y`. Both sides of `e`
contain an even number of leaves from `Y`. Also

- if `n` is odd, `|Y|=n−1 ≥ 2k+2`;
- if `n` is even, `|Y|≥n−2 ≥ 2k+2`.

Select exactly those edges whose one side contains an odd number of leaves of
`Y`. At each internal degree-three vertex the number of selected incident
edges is either zero or two. A leaf has selected degree one precisely when it
lies in `Y`. Thus the selected subgraph is a disjoint family of paths pairing
all leaves in `Y`. Edge `e` is unselected, so `a` and `b` belong to different
paths. Choose `k+1` of these paths, including their two paths, and give state
one to one endpoint of each, choosing `a,b` on their respective paths. Give
all other leaves state zero. Every selected path requires a change, and the
paths are edge-disjoint, so the score is at least `k+1`. Pendant changes at
the `k+1` one-leaves give the reverse bound. The resulting character witnesses
that the pair is not a cherry.

Consequently identical cumulative alignments imply identical cherry sets.

## 2. Deleting an oppositely coloured common cherry

If `{a,b}` is a cherry and its two states are different, its Fitch set is
`{0,1}` and its score contribution is one. For every character `g` on the
remaining leaves,

`ℓ(g extended by a=0,b=1, T) = 1 + ℓ(g, T−{a,b})`.

Here the restriction removes the two leaves and their parent, then suppresses
the resulting degree-two vertex. A root set `{0,1}` adds no further change
against the remaining subtree. Therefore

`A≤k(T)=A≤k(U) ⇒ A≤(k−1)(T−{a,b})=A≤(k−1)(U−{a,b})`

for each common cherry. This is the cumulative analogue of the standard
type-two cherry reduction used by Wilde and Fischer (2026), Section 2 and
Corollary 2.

## 3. Reconstruction from the complete cherry-deletion deck

Proposed lemma: two binary trees with the same cherry set and identical
restrictions after deletion of each cherry are equal whenever `n ≥ 9`.

Compress every common cherry into one marked leaf. Let `R,S` be the reduced
trees and `M` their marked leaves. They have at least two marked leaves; every
cherry of either reduced tree intersects `M`, since a cherry consisting of two
unmarked leaves would also have been a cherry of the original tree. For each
`a∈M`, the restricted trees `R−a` and `S−a` agree.

Choose distinct `a,b∈M`. The following elementary edge-attachment fact is the
key structural step: if two distinct binary trees agree after deletion of `a`
and after deletion of `b`, they are two of the three NNI resolutions with
incident blocks `{a}`, `{b}`, `X`, `Y`. To see this, reconstruct both trees by
attaching `a` to an edge of the common tree `R−a`. Deleting `b` identifies only
the three edges incident with `b`'s neighbour; every other attachment edge
survives distinctly. Thus different attachments with the same second deletion
must belong to that three-edge group. This is the leaf version of the
attachment argument in Wilde and Fischer (2026), Lemma 5; it is not a new
claim of priority for that structural technique.

Every further marked leaf `c` must be the only leaf of `X` or the only leaf of
`Y`. Otherwise, after deleting `c`, one can still choose `x∈X` and `y∈Y`, and
the differing quartet on `a,b,x,y` remains. This contradicts `R−c=S−c`.
Hence a block containing a marked leaf is a singleton. A block with no marked
leaf is also a singleton: a rooted binary subtree with at least two unmarked
leaves contains an unmarked cherry. After expanding marked leaves back into
two-leaf cherries, each of the four blocks has at most two original leaves.
Thus distinct original trees would have `n ≤ 8`, proving the proposed lemma.

## 4. Induction and the remaining work

Induct on `k`. For `k=1`, the cumulative alignment contains exactly the two
constant characters and the displayed split characters, so Buneman's split
representation determines the tree. For `k≥2` and `n≥2k+5`, Section 1 gives
the common cherry set. Section 2 reduces each common-cherry deletion to
`n−2≥2(k−1)+5`, so induction gives identical restrictions for all those
deletions. Since `n≥9`, Section 3 reconstructs the full tree.

The outstanding work is to encode labelled unrooted binary trees, their
restrictions, edge attachments and parity paths, and prove these structural
lemmas in the same concrete representation as the Fitch scores. The current
Lean project contains actual rooted Fitch recursion and an arbitrary common
character-position bijection, but none of those graph operations. Adding them
as unproved interface fields would not close the gap. The current paper and
Palomar bundle therefore claim the global weak theorem and its exact tie
criterion, not this proposed uniform strictness theorem.

## Finite checks

Run `python3 checks/checkpoint_uniqueness.py`. It checks constructive noncherry
witnesses and the opposite-state cherry score identity on all labelled trees
through seven leaves, and groups all labelled trees on five through nine
leaves by their cherry set and complete cherry-deletion deck. Its exact counts
are in `checks/checkpoint-uniqueness.json`. The deck has collisions at six,
seven and eight leaves, and none among the 135,135 labelled nine-leaf trees.

## Sources and novelty boundary

- Fischer, *On the correctness of Maximum Parsimony for data with few
  substitutions in the NNI neighborhood of phylogenetic trees*,
  [arXiv:2403.01282v5](https://arxiv.org/html/2403.01282v5).
- Wilde and Fischer, *A Complete Characterization of Pairs of Binary
  Phylogenetic Trees with Identical A_k-Alignments*, 2026,
  [DOI:10.1007/s00026-026-00848-4](https://doi.org/10.1007/s00026-026-00848-4).
  The sharp `n≥2k+3` theorem there concerns **exact-score** alignments. Its
  parity paths, cherry reductions and attachment analysis are relevant prior
  techniques. A claim about cumulative alignment injectivity needs its own
  argument; exact-layer injectivity alone does not supply it.

The current source search did not locate the proposed cumulative statement.
This is a bounded literature screen, not an assurance of priority.

## Independent mathematical review

A second research agent independently checked the argument on 30 November 2026
and found no mathematical counterexample or missing case in the stated route.
The parity adjustment preserves both designated leaves: each odd side of an
internal separating edge has at least three leaves, so the discarded leaf can
be chosen away from the designated endpoint. The even/odd cases guarantee at
least `2k+2` retained leaves at the claimed `n≥2k+3` bound. The parity subgraph
has degree at most two, cannot contain a cycle because the ambient graph is a
tree, and therefore pairs all retained leaves by disjoint paths. The two paths
containing the designated noncherry pair are distinct because the separating
edge is absent.

For the reconstruction step, compression leaves at least `ceil(n/2)` taxa,
hence at least five when `n≥9`. Equal deletions of two marked leaves restrict
any unequal attachment locations to the three edges at the second leaf's
neighbour. A further marked leaf can erase the distinguishing quartet only
when its incident block is a singleton. An unmarked block with two or more
leaves would contain a forbidden unmarked cherry. The resulting reduced tree
would have only four leaves, contradicting the lower bound. This also checks
the two-marked-leaf case: both remaining blocks would be unmarked singletons.

This review is mathematical source review, not kernel verification or a
substitute for the missing concrete Lean structural development. Additional
primary-source searches for cumulative/at-most-k/up-to-k global reconstruction,
`2k+5`, and cherry-deletion reconstruction found no prior source stating the
proposed cutoff; the established parity-path, cherry-reduction, and attachment
techniques in Wilde–Fischer (2026) should continue to be credited.
