# Ancestral configurations under coalescence precedences

Let the gene tree and species tree be the same rooted binary tree on a fixed set of labelled taxa. Each internal vertex is a merger of its two child lineages. An input comparison \(i\prec j\) requires merger \(i\) to occur strictly before merger \(j\). Count the distinct root ancestral configurations that occur along at least one history satisfying the comparisons.

## Event order and exact counting

Form the directed graph of descendant-before-ancestor constraints and input comparisons, including comparisons involving the terminal root merger. If there is a directed cycle, return zero. Otherwise take the transitive closure and remove the obligatory last merger at the root. For a tree with no mergers, use the empty event order.

The attainable sets of completed mergers are precisely the order ideals of the remaining event poset \(P\). Every history has predecessor-closed prefixes. Conversely, topologically order the ideal, then its complement, then the root, when present. Every ideal produces a distinct lineage configuration. The active lineages are the maximal completed subtrees and the unmerged singleton leaves. The union of the internal events in these subtrees recovers the ideal.

Let \(N(P)\) count the ideals and let \(\uparrow x\) and \(\downarrow x\) contain \(x\). Then
\[
N(\varnothing)=1,\qquad
N(P)=N(P\setminus\uparrow x)+N(P\setminus\downarrow x).
\]
An ideal omitting \(x\) omits its entire up-set. An ideal containing \(x\) contains its entire down-set, which can be removed and adjoined by inverse maps. The recurrence uses the induced order after each deletion. A memoized implementation stores transitive predecessor and successor sets from the original graph. This preserves comparisons whose paths pass through deleted events.

## Counting complexity

The problem is in \(\#\mathrm P\). After the cycle check, guess one membership bit per event and accept exactly the predecessor-closed subsets.

For hardness, use any finite poset \(Q\) on \(m\ge 2\) elements. Represent its elements by disjoint cherries and join their roots by a binary scaffold. Impose the order of \(Q\) on the cherries. Require all cherries before every scaffold merger and impose a total order on the scaffold consistent with ancestry. Omitting the terminal root leaves \(m-2\) scaffold events. The constrained poset is \(Q\) followed by a chain of length \(m-2\). Its ideals consist of the ideals of \(Q\) and the full \(Q\) with a nonempty prefix of the chain, so the count is \(N(Q)+m-2\). The known offset recovers \(N(Q)\). The construction and subtraction take polynomial time. Counting antichains is \(\#\mathrm P\)-complete, and an ideal corresponds to its maximal antichain with down-closure as inverse. The configuration count is therefore \(\#\mathrm P\)-complete under polynomial-time counting reductions. [Provan and Ball, Section 2](https://doi.org/10.1137/0212053)

The formulation comes from Lappo and Rosenberg, Section 10.3. [Lappo and Rosenberg, Section 10.3](https://doi.org/10.1016/j.dam.2023.09.033)

## Verification

Lean proves the exact recurrence and the empty-order count for finite event sets in a preorder. The event-to-lineage correspondence and the counting reduction are proved above. The exact checker compares the recurrence with downward-closed subsets, checks cycles including comparisons involving the root, and compares actual lineage frontiers against the cherry-scaffold offset.

Build in the pinned Lean project with `lake build` in `lean/`. Run `python checks/verify.py` for the exact checks. The [source archive](palomar-source.zip) includes the theorem statements and Comparator configuration.
