# Softwired parsimony beyond tree-child networks

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Network construction](orchard.py) · [Lean statements](lean/palomar/CoverTransfer/Challenge.lean) · [Proof scope](SCOPE.md)

An *omnian* is a nonleaf whose children are all reticulations. The approximation behaviour depends on whether the bound counts omnians on each directed path or in the network as a whole.

* With at most one omnian and at most three reticulations per root-to-leaf path, no polynomial algorithm guarantees a sublinear factor in the number of taxa unless $\mathrm P=\mathrm{NP}$. This holds for one binary character on temporal stack-free tree-sibling orchards of logarithmic height. The [bounded-degree colouring gap](https://i11www.iti.kit.edu/_media/teaching/winter2006/graphclustering/cgw-cqi-05.pdf#page=10) yields instances with score one or linear score.
* With $b$ omnians in total and $p$ observed states, a factor two takes $p^b$ times polynomial time. For fixed alphabet size, logarithmically many omnians are allowed. Every superlogarithmic allowance rules out a constant factor under the [Exponential Time Hypothesis](https://cseweb.ucsd.edu/~russell/ipz.pdf).
* For tree-child networks, the graph cover construction gives APX-completeness even for temporal normal networks with one binary character.

## Colour tests

An incident vertex can supply either of the two required states for a hyperedge. The construction reads the states on its ports in test order. The exact optimum is one plus the minimum, over all port assignments, of the number of adjacent changes along the port chains plus the number of tests with no matching incident port. Rounding each word to its first bit leaves at most the maximum degree times this excess score in monochromatic edges. Sections 2 through 4 give the switching proof, the orchard reductions and the Boolean encoding. The score can differ from that of every static assignment.

```python
from orchard import minimum, static

edges = [e for e in [(0, 1), (1, 2), (0, 2)] for _ in range(3)]
assert static(3, edges) == 3
assert minimum(3, edges) == 2
```

## Source, status and prior work

Frohn and Kelk define softwired parsimony (SPS) by choosing a displayed tree on all the taxa and minimizing the number of edges across which a single character changes. Proposition 4 gives a polynomial factor two for every character alphabet on rooted binary tree-child networks. Their tightness example concerns their algorithm. Section 5, p. 144 asks whether the factor can be improved, whether a PTAS is possible, and what happens on classes such as orchard networks. These are catalogue questions `frohn2025-2approximation.3`, `.4`, and `.1`, respectively. [Publisher’s version](https://doi.org/10.1007/s10479-024-06452-0)

Fischer, van Iersel, Kelk and Scornavacca, Theorem 4.3, prove exact NP-hardness on binary time-consistent tree-child networks with a binary character. Their Theorem 4.7 gives an approximation lower bound on nonbinary networks, including temporal tree-child networks. Theorem 4.8 concerns general binary networks. [Fischer et al.](https://doi.org/10.1137/140959948)

## A reduction for graphs and hypergraphs

Let H have n ≥ 2 vertices and m hyperedges, each of size r ≥ 2. All edges and vertices are explicitly listed and unweighted. A cover meets each hyperedge. Write τ(H) for its minimum size. Use two labelled copies of each hyperedge, ordered globally. Each leaf mentioned below has a distinct taxon name. Its assigned character state is either 0 or 1.

1. Replace the n leaves of a rooted binary scaffold by gates g(v). Each gate has a private state-0 leaf a(v) and a downward path ending at a second private state-0 leaf b(v). On the path put one tree vertex, called a port, for every incident edge copy, in the global order. For an isolated vertex the path is a single edge to b(v).
2. For each copy of an edge with endpoints v₁,…,vᵣ, take its distinct ports p₁,…,pᵣ. A reticulation h₁ has parents p₁,p₂. For 2 ≤ j ≤ r−1, hⱼ has parents hⱼ₋₁,pⱼ₊₁. Give the final reticulation one private state-1 leaf x. A binary graph edge needs just h₁. Every port has one continuation child and one outgoing selector arc.

The construction takes O(n+rm) vertices, arcs and time given incidence lists in copy order. The root has two children. All other internal vertices have degrees (1,2) or (2,1). Time can strictly increase down the scaffold and gates, with the ports and reticulations for each copy sharing a later time, strictly increasing from copy to copy. Leaves can be placed last. Thus the network is acyclic and temporal in the convention where arcs into reticulations preserve time and other arcs increase time. An added root stem, when required by convention, has zero optimum cost.

**Graph case.** Every nonleaf has a child of indegree one. No arc into a reticulation is a shortcut because the parents lie on distinct private chains, and paths leaving such a chain through a reticulation end at a public leaf. A non-reticulation arc cannot be a shortcut since its head has a unique parent. Thus the network is normal (tree-child and without shortcuts). Each reticulation is the parent of a leaf.

**Switchings and displayed trees.** Retain exactly one parent per reticulation. In this directed spanning tree discard unlabelled dead ends recursively and suppress unary vertices, including an initial stem if necessary. This gives a displayed tree. Conversely, the embedding of a displayed binary tree specifies the needed incoming arcs and can be completed arbitrarily at unused reticulations. All taxon leaves already lie in the embedding. Pruning and suppression cannot increase cost. An optimal labelling of the resulting displayed tree pulls back at the same cost. Interpolate a suppressed path with at most one change and give each pruned branch the value at its attachment. We may therefore score on the entire switching, including unlabelled branches. This is the switching equivalence in Fischer et al., Lemma 4.5 and Corollary 4.6. The separate decoding argument below handles solutions supplied without their switching certificate.

**Cover to switching.** For a cover D set the scaffold and all gates to 0. Set all ports on a chain to 1 if its vertex belongs to D and to 0 otherwise. For each copy choose the retained route from a port of D to x and label the route 1. A path from any one port to x can be selected by the binary chain of choices. Each unused selector piece attaches to one retained port and has no fixed leaf below it. Give it the attachment state. All paid edges are the entry to, and exit from, a nonempty selected port chain, so SPS ≤ 2|D|.

**Switching to cover.** Take any extension costing s. Select every vertex with some port in state 1, obtaining D₀. Each of these vertices costs at least two changes on its own private path from a(v) through g(v) to b(v), since both ends are 0. These paths share no edges. If a hyperedge misses D₀, the retained route to its public leaf starts at a 0 port and ends at a 1 leaf. Each copy therefore contributes a further change. The two routes are disjoint in edges and use no private-path edges. All edge copies have separate selectors. If u edges miss D₀, then s ≥ 2|D₀|+2u. Add one endpoint of each missed edge to get a cover D of size at most s/2. In particular,

```text
SPS(N(H)) = 2τ(H),             |D| − τ(H) ≤ (s − SPS(N(H)))/2 .
```

**Decoding if only a tree is returned.** A switch embedding need not be supplied. In the displayed tree the lowest common ancestor of a(v),b(v) is the gate g(v), since their retained paths diverge at the gate. The gates have disjoint descendant leaf sets. Each public leaf x lies under exactly one gate, which identifies its chosen endpoint. Route each copy to that endpoint and complete unused choices arbitrarily. The resulting displayed tree is the given tree since the attached public leaves occur in fixed order along each chain, the private leaves and scaffold are fixed, and all other selector paths are pruned. Find a minimum-change extension by tree dynamic programming, lift it to this switching, and apply the preceding rounding. All steps take polynomial time. This gives an L-reduction with constants 2 and 1/2. For pure gap decisions the optimum equality suffices.

## Consequences for tree-child networks

For `frohn2025-2approximation.4`, Alimonti and Kann’s Theorem 3.1 establishes APX-completeness for minimum vertex cover on graphs of maximum degree three. The graph reduction gives APX-hardness already on temporal normal networks having at most six ports per vertex chain. Membership in APX follows from Frohn and Kelk’s Proposition 4 and a switching as a polynomially scorable certificate. The full tree-child optimization problem is APX-complete and has no PTAS unless P = NP. This consequence uses the published bounded-degree theorem. [Alimonti and Kann](https://doi.org/10.1016/S0304-3975(98)00158-3)

For `frohn2025-2approximation.3`, the graph reduction accepts unbounded degree. Any fixed factor $\alpha<2$ for softwired parsimony gives the same factor for vertex cover. The Unique Games conjecture therefore gives a fixed-factor obstruction by Khot and Regev's theorem. The September 2026 preprint states a deterministic NP-hard gap on simple unweighted graphs for each fixed factor below two. The implication for parsimony uses that result as a premise. A factor that approaches two as a function of input size requires a different analysis. [Khot and Regev](https://doi.org/10.1016/j.jcss.2007.06.019) · [Fixed-factor transfer and proof scope](SCOPE.md)

## Orchard networks

**Cherry reductions.** Reduce copies in reverse global order. All ports of the current copy have their own b(v) as the continuation child. At the last selector reticulation cut the arc from the last port by a reticulated cherry consisting of x and that port’s private b(v). Suppressing the port and reticulation exposes x under the preceding reticulation. Repeat down to h₁, cutting its second port. At the remaining first port, x and b(v₁) form an ordinary cherry. Delete x and suppress the port. The residual graph is exactly the construction on the earlier copies. After all copies the remaining binary tree reduces by ordinary cherries. This proves orchard membership under van Iersel, Janssen, Jones and Murakami’s Definition 4. [Orchard networks, §2](https://doi.org/10.1007/s11538-022-01037-z)

**Removing reticulation stacks.** Optionally replace every selector link hⱼ→hⱼ₊₁ by hⱼ→t→hⱼ₊₁. Give t a second child, a side reticulation s with a new private 0 leaf w. Its other parent d has its own private 0 leaf z. Attach each d as an additional distinct scaffold tip, choosing the enlarged scaffold so that its restriction to the gates is the original scaffold. Every reticulation has a non-reticulation child. Each selector reticulation has a port parent with a non-reticulation continuation sibling, and every side reticulation has z as a sibling. These are the stack-free and tree-sibling conditions. To see temporality, allocate successively increasing time slots to the hⱼ in each copy, and disjoint later slots to the next copy. Put each port at the time of its selector child. For each subdivided link give t, d and s the time of hⱼ₊₁. All scaffold internal vertices and gates can precede these slots, and leaves can follow them. An intermediate t with two reticulation children witnesses failure of the tree-child condition for r ≥ 3.

The upper bound retains d→s and assigns 0 along that side branch. The t vertices on the retained route inherit its state. Residual selector pieces inherit their attachment state. The lower bound still uses disjoint private paths and routes ending at x. If only the displayed tree is given, remove the new w,z leaves, suppress unary vertices and use the original gate decoding on the restriction. That restricted tree is displayed by the undecorated construction and its score can only decrease. For orchard membership reduce in reverse copy order as before. When the last port is removed and x lies below an intermediate t, cut t→s using the reticulated cherry (w,x). Suppression of t and s leaves x under the preceding hⱼ and makes w,z an ordinary cherry at d. That cherry can remain until the final scaffold tree. Iterating gives the required reduction sequence.

For `frohn2025-2approximation.1`, Dinur, Guruswami, Khot and Regev’s Theorem 1.1 gives NP-hardness of approximating r-uniform vertex cover within r−1−ε for each fixed r ≥ 3 and ε > 0. Their §2, “Weighted versus unweighted”, explicitly transfers the result to unweighted instances. For any proposed constant c ≥ 1 choose a fixed r and ε with r−1−ε > c. The construction then has polynomial size and a c-approximation would contradict the theorem unless P = NP. Thus even the simultaneous restrictions to binary, temporal, stack-free, tree-sibling orchard networks do not permit any uniform constant approximation for one binary character. The rank r varies with the proposed constant. [Dinur et al., Theorem 1.1](https://cims.nyu.edu/~regev/papers/hyper_vc.pdf)

## A positive extension controlled by the number of vertices lacking a tree child

For a general rooted binary network N, let b count the nonleaf vertices u whose children all have indegree two. This definition includes reticulations and the root when applicable. Let p be the number of observed states. An optimal extension may use only those states, since mapping every unobserved state to one observed state preserves the fixed labels and cannot create a new change.

**Enumerating auxiliary labels.** For each such u choose one outgoing arc u→r, subdivide it by a tree vertex t, and attach a private leaf to t. The chosen arcs have distinct tails. The subdivision supplies a tree child at each omnian, preserves all other tree children and has a leaf child of its own. The result M is binary tree-child. For any switching in N extend it to M by preserving which original parent of each r was chosen. The arc u→t exists even if the arc t→r is discarded. Extend a minimum labelling on the full switching by putting the state at u on t and its new leaf. Retained original arcs have exactly their former cost. Conversely every switching in M projects to one in N by preserving the corresponding parent choices. Removing the new leaves and suppressing the subdivisions can only reduce its cost. Consequently the minimum of OPT(M) over the pᵇ assignments to the new leaves equals OPT(N).

Run the algorithm of Frohn and Kelk for each assignment and project its returned switching. Keep the least-cost projection. The assignment furnished by an optimum in N guarantees cost at most 2 OPT(N). Running time is pᵇ times a polynomial in the input size. In particular it is polynomial for fixed b with arbitrary p, and for a fixed alphabet when b = O(log |N|). The b = 1 class genuinely extends tree-child networks, for example a single three-parent selector resolved as a chain of two binary reticulations with its ports on three separate private paths.

**A single polynomial run.** For p ≥ 2 replace each new leaf by any rooted binary pendant tree containing exactly one taxon of each of the p states. The network stays tree-child. Given an optimum in N, assign t and every new internal pendant node the state at u. Exactly p−1 terminal edges differ in each pendant. Conversely, deleting all change edges of the labelled pendant tree separates it into monochromatic connected components. Because all p states occur, there are at least p components and hence at least p−1 changed pendant edges. These edge sets are pairwise disjoint. Projection of a solution of cost s to N therefore gives cost at most s−b(p−1). The augmented optimum is exactly OPT(N)+b(p−1). Applying the factor-two approximation once and projecting gives cost at most 2 OPT(N)+b(p−1), with O(bp) additional vertices. A constant character (p = 1) has score zero. For arbitrary $p$, a single choice of any observed state on all auxiliary leaves adds at most $b$ before approximation. Projection gives cost at most $2\,\mathrm{OPT}+2b$. Choosing the better of these bounds before the run gives $2\,\mathrm{OPT}+b\min(2,p-1)$. For growing alphabets these arguments leave the factor-two guarantee open at logarithmic $b$.

## Finite checks

Run from this directory with Python 3.10 or later.

```sh
python3 -B checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The cover checker builds each labelled input separately, verifies binary degrees, acyclicity and existence of a temporal labelling by contracting equal-time components, and independently constructs a cherry reduction without gadget annotations. It tests the tree-child and shortcut conditions on graph instances, and the tree-sibling and stack-free conditions on the refined family. It enumerates every switching of each test network. Direct two-state dynamic programming on the whole switching must agree with the Fitch recursion after pruning and suppressing. A minimum-cost extension for each switching is rounded and checked against its cost. Each network optimum is checked against twice the brute-force minimum vertex cover.

The auxiliary-leaf checker compares both optimum identities for binary and multistate characters on the graph with a single three-endpoint edge. Its checks use exact switchings and labelled trees. [Proof scope](SCOPE.md)

The orchard checker compares exhaustive switchings against the ordered port algorithm on small networks. It checks path bounds, repeated tests and the clause encoding. The manuscript describes the hypotheses behind the hardness transfer. [Lean declaration map](lean/palomar/CoverTransfer/formalization.yaml)
