# State-dependent destinations in Neyman's triplet model

Neyman's Model 1 gives every state the same positive holding rate \(\lambda\). The conditional probability that a jump from state \(i\) leads to state \(j\) is \(R_{ij}\). The matrix \(R\) is row-stochastic and has zero diagonal. Its entries can depend on both states. Neyman's closed transition formulas use the specialization in which all off-diagonal entries equal \(1/(s-1)\) for an alphabet of size \(s\). [Neyman, Eqs. (11) to (14)](https://doi.org/10.1016/B978-0-12-307550-5.50005-8)

Given \(k\) jumps on an edge of length \(t\), the transition matrix is \(R^k\). Averaging against the Poisson count at rate \(\lambda\) gives
```math
P(t)=e^{-\lambda t}\sum_{k\ge 0}\frac{(\lambda t)^k}{k!}R^k
    =\exp\bigl(\lambda t (R-I)\bigr).
```
The equality follows because the scalar matrix \(-\lambda t I\) commutes with \(\lambda t R\). The generator has diagonal entries \(-\lambda\), nonnegative off-diagonal entries \(\lambda R_{ij}\), and zero row sums. The Poisson mixture has nonnegative entries and unit row sums. Tavaré records the four-state Kaplan–Risko generator. Rao and Teh give the finite uniformization identity for any initial distribution. [Tavaré, p. 66](https://www.columbia.edu/cu/simontavare/STpapers-pdf/T86.pdf#page=6) · [Rao and Teh, Proposition 1](https://www.jmlr.org/papers/volume14/rao13a/rao13a.pdf#page=6)

Let \(T\) be the time from the root to each tip and \(u\) the time from the sister split to its two tips, with \(0\le u\le T\). Given root distribution \(\mu\), the probability of outgroup and sister labels \((a,b,c)\) is
```math
\sum_{i,j}\mu_i P(T)_{ia}P(T-u)_{ij}P(u)_{jb}P(u)_{jc}.
```
The factorization uses branch independence conditional on the states at branching points. Sum over each of Neyman's disjoint classes. They consist of all distinct labels, each possible singleton differing from the equal pair, and all equal labels. On a binary alphabet the first class is empty. The second and third tips are interchangeable because the two sister branches have the same kernel. The root distribution may be a point mass or any supplied distribution. [Neyman, Eq. (1) and pp. 15–19](https://doi.org/10.1016/B978-0-12-307550-5.50005-8) · [Felsenstein, Eqs. (1) to (5)](https://doi.org/10.1007/BF01734359)

For the symmetric destination matrix, write \(A\) for the matrix with all entries \(1/s\). Then \(A^2=A\) and
```math
P(t)=A+\exp\!\left(-\frac{s\lambda t}{s-1}\right)(I-A).
```
The diagonal and off-diagonal entries are Neyman's Eqs. (13) and (14). For a directed example, let \(0\) and \(1\) jump only to each other, and let \(2\) jump only to \(0\). With positive terminal edges, all-distinct labels have zero probability from root state \(0\) and positive probability from root state \(2\).

Run `python -B checks/verify.py` for the exact rational checks. They compare the two matrix series within certified remainder bounds and check the labelled enumeration against a second calculation using equal-pair events. The [Lean scope](CLAIM_MAP.md), [proofs](lean/NeymanDirected/Main.lean), and [standalone archive](palomar-source.zip) cover the transition and equality-cell identities.

The-Anh Vu-Le directed the research. OpenAI Codex developed the directed-model derivation, checks and formalization.
