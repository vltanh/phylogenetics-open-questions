# Evaluating the count

A core has ordinary leaves, binary forks and marks at parents of reticulations. Normality forbids an equal mark strictly below another. Write $F(o,s,d)$ for the number of canonical normal cores with fixed sets of $o$ ordinary labels, $s$ single labels and $d$ paired labels. The single and paired sets are disjoint. Every fork puts the child containing the least ordinary leaf first.

## Pending marks

A single label can sit above any vertex. With $o>0$ and $s$ singles already present, the available positions number $2o+s+2d-1$. The [insertion proof](../lean/OneComponentNormal/Insert.lean) establishes this multiplier by Pascal's identity in the [scalar recurrence](../lean/OneComponentNormal/Scalar.lean). Thus $F(o,s,d)=(2o+2d-1)^{\overline s} B(o,d)$, where $B(o,d)=F(o,0,d)$ and the superscript denotes a rising factorial.

## Paired marks

For $q=d-\ell-r$ write $W(a,\ell,q)=(2a+2\ell-1)^{\overline q}$. The [paired step](../lean/OneComponentNormal/TableDefs.lean) computes

$$
\begin{aligned}
B(o,d)={}&[o=1,d=0]\\
 &+\sum_{a=1}^{o-1}\sum_{\ell=0}^{d}\sum_{r=0}^{d-\ell}
 \binom{o-1}{a-1}\binom d\ell\binom{d-\ell}r\\
 &\qquad\cdot W(a,\ell,q)B(a,\ell)W(o-a,r,q)B(o-a,r).
\end{aligned}
$$

Choose the other left ordinary leaves, the pairs entirely on the left and the pairs entirely on the right. Each remaining label contributes a single mark to both children. Rows with fewer ordinary leaves contain all child values. The [summand count](../lean/OneComponentNormal/TableBounds.lean) through row $m$ and column $k$ is $\binom m2\binom{k+3}3$.

## Boundary profiles

With two ordinary labels, independent permutations give $F(2,s,d)=s!(d!)^2\binom{2d+s+2}s$. With three, the singleton child cannot carry a double mark. Choosing the $j$ pairs entirely on the other side yields

$$
 F(3,0,k)=3\sum_{j=0}^k\binom kj ((k-j)!)^2(j!)^2\binom{k+j+2}{k-j}.
$$

The [boundary proofs](../lean/OneComponentNormal/Boundary.lean) use the same insertion multiplier. Choosing the ordinary triple supplies the factor $\binom n3$ for the network count at $k=n-3$.
