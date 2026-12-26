# Manuscript and Lean statement map

| Manuscript | Draft declaration in IncompleteDistanceChallenge | Unfinished work |
|---|---|---|
| Theorem 1, exact universal mask | universalMask | Prove that anchored quartet calls determine the hierarchy and construct the shared-leaf ambiguity on every larger set. |
| Theorem 1, matching comparison | matchingQuartet | Derive the relevant four-point gaps from the rooted height representation and prove the thresholded comparison. |
| Theorem 1, matching radius | matchingSharp | Construct the pair of quartet metrics and graft an arbitrary subtree onto another tip. |
| Theorem 1, complete radius | completeSharp | Prove the complete quartet bound and the midpoint construction. |
| Theorem 2, sparse reconstruction | anchorComponents | Show each true clade appears at a threshold and each component is a true clade. |
| Theorem 2, height error | anchorHeight | Identify the common-ancestor height and bound the error in the three inputs. |
| Theorem 2, sparse sharpness | anchorSharp | Verify the seven observed coordinates of the five-leaf obstruction. |
| Theorem 2, exact weights | anchorExactWeights | Use the available ancestor pairs to determine all heights, and vary a missing height in the positive region. |

A binary tree is expressed by its hierarchy rooted at the neighbor of
the designated anchor. The hierarchy is laminar, has exactly two
children at every nonsingleton clade, and has positive lengths encoded
by increasing heights. All nested internal vertices are required to
be separated by at least the requested gap. In the mask definition
either ordering of a pair marks it observed.

The matching algorithm's BUILD stage, Kruskal's implementation and
edge clipping, the runtime analysis and the sampling bounds are
proved or described in the manuscript. Lean states the quartet
decision and the threshold-component criterion rather than
formalizing sort, union--find and BUILD as algorithms. No source
assessments are claimed as independent.

Eight library proofs remain unfinished. The Challenge has eight
intentional holes. Lean elaboration, kernel verification and
Comparator were deferred.
