# Specializing the crossing recurrence

Every pair of leaves induces a cherry. Every three-element leaf set induces the same rooted shape. Consequently a five-leaf even copy that crosses the root can be chosen in $\binom a2\binom b3+\binom a3\binom b2$ ways at a split of sizes $a,b$.

The [selection proof](../lean/EvenFive/Selections.lean) identifies the general count with the polynomial recurrence at five leaves. The [energy argument](all-size-theorem.md) describes equality. The [manuscript](paper.pdf) gives the exact sharp bounds for powers of two and three times powers of two.
