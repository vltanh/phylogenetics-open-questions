# Site dependence in a network likelihood

Jin, Nakhleh, Snir and Tuller use iid alignment columns in §2.2. Their second research direction in §5 asks for a network likelihood that models dependence between columns and specifically suggests an HMM. Snir and Tuller’s NET-HMM supplies this model in §2.2 and gives likelihood and decoding algorithms in §2.3, pp. 629–632. [Original question, p. 2609](https://doi.org/10.1093/bioinformatics/btl452) · [NET-HMM, pp. 625–644](https://doi.org/10.1142/S021972000900428X)

A hidden state specifies the displayed tree used by a site, and its emission distribution gives the likelihood of a column on that tree. Initial-state and successive-state transition probabilities define a distribution on paths through the alignment. The likelihood sums the path probabilities weighted by the column emissions. For example, a persistent two-state chain with different emission distributions can induce dependence between successive columns. One may maximize over paths for decoding. The model supplies a concrete answer to the development request, which asks for neither a unique dependence model nor a guarantee of identifying its parameters.

For each path $h_1,\ldots,h_n$, the contribution is
$$
p(I\to h_1)L(S_1\mid\Upsilon(h_1),q)\prod_{i=2}^n p(h_{i-1}\to h_i)L(S_i\mid\Upsilon(h_i),q).
$$
As printed, equation (2) omits $L(S_1\mid\Upsilon(h_1),q)$. That factor initializes the forward recurrence in equation (3). Without it, a one-column alignment would have likelihood one for every observed column. [Snir and Tuller, pp. 629–632](https://doi.org/10.1142/S021972000900428X)
