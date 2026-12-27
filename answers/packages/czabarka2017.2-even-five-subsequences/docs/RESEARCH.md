# From growth to optimality

Let $f_i(a)$ count copies of $E_i$ in $E_a$. To compare a split with the even split, break its parts into floor and ceiling halves. Pair the floor half of each part with the ceiling half of the other. The linear terms in the change of crossing counts use the inequalities

$$f_i(a)f_j(b)\ge f_j(a)f_i(b)\qquad(i\le j,\ a\le b).$$

The quadratic term is zero or a product of these differences. Only pattern sizes through the ceiling half of the target enter this argument.

For fixed cutoff $K$, assume optimal split inequalities for all indices up to $K$. The [deletion and doubling estimates](../lean/EvenFive/Averages.lean) control growth below the root. The [relative increment](../lean/EvenFive/Load.lean) is $D_k(m)=m(1-f_k(m-1)/f_k(m))$ for $m\ge k$. The [spacing estimate](../lean/EvenFive/Spacing.lean) bounds the gap in the crossing contribution. The [error estimate](../lean/EvenFive/Growth.lean) absorbs the internal contribution. This proves $D_{k+1}(m)>D_k(m)$ for consecutive eligible sizes within the cutoff and hence the displayed order. Induction on $K$ gives the [general result](../lean/EvenFive/Optimum.lean).
