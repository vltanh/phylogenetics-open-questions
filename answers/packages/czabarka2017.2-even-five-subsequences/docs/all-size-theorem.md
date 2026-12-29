# Five-leaf maximizers

A host maximizes the number of induced copies of $E_5$ if and only if every subtree of size at least five splits into floor and ceiling halves. Smaller subtrees can have any shape.

The potential $P(n)=n(n-1)(n-2)(n-4)(7n-11)/1260$ turns the difference between the potential and the count into a sum of split penalties. The sum is bounded below by $-n/63$, and on an even host it is at most $n^3/108$. At any unbalanced root of size at least seven the penalty alone exceeds $n^3/108+n/63$. Direct counts handle smaller trees. At a balanced split the root term is fixed and equality requires both child counts to be maximal.

See the [all-size proof](../lean/EvenFive/AllSizes.lean) and [leaf-subset theorem](../lean/EvenFive/Selections.lean).
