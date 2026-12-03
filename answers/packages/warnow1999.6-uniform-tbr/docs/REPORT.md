# Manuscript and Lean statement map

| Manuscript | Declaration | Unfinished work |
| --- | --- | --- |
| Section 2, minimum-disagreement interpretation | `UniformTBR.scoreCostBridge` | Identify optimal root states and prove the Fitch recursion gives the free minimum. |
| Equation (1) | `UniformTBR.scoreDifference` | Show rerooting after suppression and subdivision preserves the minimum score on each rooted component. |
| Lemma 2 | `UniformTBR.fitchBounds` | Normalize the finite weighted list and carry the independent conditional recursion through the induction. |
| Equations (2) and (3) | `UniformTBR.attachmentBounds` | Factor the off-path events given the path bits and prove the parity formula for the endpoint bits. |
| Theorem 1, population margin | `UniformTBRChallenge.populationMargin` | Transport the conditional law and score between displays of the same leaf splits. Apply the difference and probability bounds. |
| Theorem 1, empirical margin | `UniformTBRChallenge.simultaneousMargin` | Apply the exponential moment estimate and bound the number of distinct split sets represented by cuts and ordered attachment choices. |

The paper gives the geometric correspondence between the path witness and
an unrooted TBR move. The draft still needs the formal bridge between the
rooted displays and those geometric operations, including invariance under
rooting at a different edge. The library contains six `sorry` proofs.
The Challenge contains three intentional proof holes. The statement map
was checked against the TeX by the drafting agent. No independent review
or Lean elaboration is recorded.

The arithmetic and small-tree enumeration checks are executable
independently of Lean. They supplement the manuscript proof.

## Remaining question

The proof cancels the free component scores because a single move
reconnects the same two components. A sequence of such moves changes
the generating-tree reference point, so this comparison does not
iterate to a global likelihood or parsimony ordering. Establishing or
refuting the uniform global parsimony claim on caterpillar generators
still requires a comparison with more distant topologies.
