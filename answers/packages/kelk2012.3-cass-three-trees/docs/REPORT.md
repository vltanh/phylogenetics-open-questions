# Source conventions and evidence

[Paper](paper.pdf) · [Formal scope](FORMALIZATION.md) · [Witness data](../checks/witness.json) · [Checks](../VERIFICATION.md)

## Question

[Kelk, Scornavacca and van Iersel](https://doi.org/10.1109/TCBB.2011.128) ask in Sections 7.3 and 8, pp. 529 and 533, whether CASS minimizes level for the softwired clusters of exactly three binary trees. Different clusters of an input tree can be witnessed by different switchings. Figure 9 on p. 526 supplies the four-tree instance. Figure 10(a) on p. 529 supplies the optimum network used in the construction. The cluster union here differs precisely by omission of `{1,5}`.

## Algorithm

[Van Iersel, Kelk, Rupp and Huson](https://arxiv.org/abs/0910.3082) define a simple level-$k$ network in Section 2 by requiring reticulation number exactly $k$ and only pendant cut edges. Section 3 describes the component decomposition. The input has connected incompatibility graph, covers every taxon and has no unseparated proper nonsingleton. Hence its simple-network subproblem is the full instance.

Section 4 and Algorithm 1 use proper ST-sets. The text specifies a stem above the root and omits collapse in the step before removing a dummy. [Kelk et al., author manuscript](https://arxiv.org/abs/1103.1834) allow the entire active set as an ST-set. Appendix A.2 keeps the block `34` on the base tree for the sequence `(1,5,dummy)`. A dummy is a budget-consuming step with no taxon loss.

The search for exclusion permits either ST-set definition at each step, a dummy that leaves the blocks unchanged, and a real deletion that defers its collapse with the next step forced to be a dummy. In the deferred case the dummy can also perform the pending collapse. The final exact tree is tested before the immediately reversed compression. The search includes a double subdivision on one edge. The successful budget-four trace uses distinct edges and no dummy, so the negative result does not require the extra freedom to attach twice on one edge.

## Independent checks

The [graph search](../checks/independent.py) uses explicit arcs, a fresh topological traversal and an incoming-parent choice at each reticulation. At starting budget three it checks the unpruned pair totals against the manuscript. The [slot check](../checks/wiring.py) follows both positive constructions, compares every row update with the paths and clades obtained from the physical edges and tests fresh attachments on those diagrams. The [input checker](../checks/inputs.py) reads the manuscript diagrams and switching table, parses the Newick trees, and compares the level-three and proper-trace graphs against the arrays in Lean.

The [implementation replay](../checks/native_replay.py) calls [PhyloCass](https://github.com/leovaniersel/PhyloCass/tree/9adde9de121d663c02e5ed1e55811bcd60789ed0) in softwired mode without a time or network cap. The published input and the three-tree input fail at budget three. On the three-tree input the routine returns a representing level-four network at budget four. This is an implementation check independent of the mask search.
