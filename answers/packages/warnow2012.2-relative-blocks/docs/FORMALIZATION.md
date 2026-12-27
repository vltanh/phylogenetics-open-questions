# Proof map for relative bins

For a fixed finite set of leaves, `triples_consistency` in [Quartet.lean](../lean/RelativeBlocks/Quartet.lean) proves that the probability of any error in the rooted triples tends to zero. The related `tree_recovery` in [Tree.lean](../lean/RelativeBlocks/Tree.lean) covers a reconstruction rule with a specified safety radius, including the neighbor joining application. [Main.lean](../lean/RelativeBlocks/Main.lean) gives the theorem statements in paper order. The entries below use the short names in `RelativeBlocksProof`. Each has a statement in `RelativeBlocksResult` and a comparator target in `RelativeBlocksChallenge`.

## Inputs

A single probability space carries an infinite sequence of families. The sample at ancestral length $k$ consists of the first $k$ families. In [Data.lean](../lean/RelativeBlocks/Data.lean), [SignDefs.lean](../lean/RelativeBlocks/SignDefs.lean) and [EnergyDefs.lean](../lean/RelativeBlocks/EnergyDefs.lean), $P_i$ is the cumulative length after $i$ families at one leaf. The observed word is the prefix of the sign sequence $Y$ ending at $P_k$. The signed sum of family $i$ is

$$
X_i = \sum_{P_i \le t < P_{i+1}} Y_t.
$$

* `signModel` requires $P_0=0$, monotonicity and measurable finite prefix histories. On each event fixing $P_0,\ldots,P_k$, every product $Y_s Y_t$ must be integrable. Its integral over that event must be the event probability for $s=t$ and zero otherwise. This is a condition within each leaf. It allows dependence across leaves.
* `lengthLaw` requires independent identically distributed length increments of finite second moment with specified mean $a$. For recovery, every leaf has $a>0$.
* `pairLaw` requires the pairs of family sums $(X_i,Z_i)$ to be independent and identically distributed across ancestral families, with each coordinate centered and in $L^4$. Their second moments must equal the respective mean lengths $a,d$ and their cross moment must equal $c$. The coordinates of a pair may be dependent.

For an application to the word model, the paper supplies the construction of these random objects. Families descend independently from independent fair root signs. Each inherited sign gives at most one descendant at a given leaf, and inserted signs are independent and fair. Conditional on the length and inheritance choices, the leaf signs are independent and fair, giving the required orthogonality after averaging on each history event. The positive mean and independent families give an infinite concatenation almost surely. Values on null events may be chosen to preserve the prefix conventions.

## Correspondence with the manuscript

| TeX label | Lean declarations | Mathematical content |
| --- | --- | --- |
| `lem:edge` | `edge_spin`, `word_spin`, `ancestral_spin`, `ancestral_length` | Expected signed sums for a symbol and a word, then products of the signed and length multipliers along a path. |
| `lem:path` | `fork_moment`, `edge_length_pos`, `normalized_path` | The fork cross moment, positivity of each edge length and the normalized exponential formula. |
| `lem:path` | `sign_moments`, `fair_history`, `random_family_moments`, `pair_law_of_fair` | Independent fair signs at each fixed length give the moment identities. Conditioning on finite length histories supplies the orthogonality used in the endpoint argument. |
| `lem:drift` | `prefix_bound`, `length_drift` | For independent centered increments of variance at most $v$, the probability that a prefix through $k$ exceeds $R$ in absolute value is at most $kv/R^2$. The radius $k^{101/200}$ suffices. |
| `lem:bins` | `grid_membership`, `grid_rates` | If the length per family has a positive limit in probability, a deterministic grid of bounded size contains the random count with high probability. Its lower bound diverges and its upper bound times the allowed endpoint displacement is $o(k)$. |
| `lem:bins` | `streaming_bins`, `streaming_cut`, `streaming_halving` | The running minimum changes the count by a power of two. Quotient and remainder give the exact floor endpoint, and adding adjacent fine sums gives the exact coarse sum. |
| `lem:endpoint` | `cut_drift`, `length_limit`, `minimum_length` | Under prefix drift at most $R$, the displacement at each endpoint is at most $2R+a+1$. The individual and minimum observed lengths per family converge to the corresponding means and their minimum. |
| `lem:ideal` | `ideal_moments`, `ideal_tail`, `adaptive_ideal` | Expectation, variance and Chebyshev bounds for the energy of ideal bins, followed by a finite union bound for data-dependent selection. |
| `lem:signs` | `discrepancy_bound`, `discrepancy_tail` | For displacement at most $D$, the squared error has integral at most $2bD$ times the mass of a fixed history. Markov's inequality and summation over histories control the joint event of small displacement and large error. |
| `thm:convergence` | `selected_error`, `dot_transfer`, `cosine_bound`, `measured_limits` | Vanishing residual energy per family, stability of the dot product by Cauchy–Schwarz, the cosine bound and the joint conclusions for measured energies and cross sum. |
| `thm:convergence` | `cosine_limit`, `distance_limit`, `pair_path_limit` | The empirical cosine tends to $c/\sqrt{ad}$. The clipped negative logarithm converges to the additive path distance. |
| `thm:tree` | `safety_recovery`, `tree_recovery` | A simultaneous bound on the finite distance vector gives recovery under a deterministic safety hypothesis. |
| `thm:tree` | `triples_radius`, `triples_consistency` | For a resolved split system with an outgroup, strict comparisons recover the rooted triples within a proved error radius and hence with probability tending to one. |

### From the branch model to moments

[BranchDefs.lean](../lean/RelativeBlocks/BranchDefs.lean) takes a branch mean $m_e$, survival probability $p_e$ and conditional correlation $\theta_e$ with $0<p_e\le1$, $p_e\le m_e$, $0<\theta_e\le1$ and $(p_e\theta_e)^2<m_e$. In [Branch.lean](../lean/RelativeBlocks/Branch.lean), `edgeLaw` supplies the action of the conditional expectation operator on scalar multiples of signed sums and lengths. The paper justifies that input by linearity and the symbol laws. It derives finite second moments of family lengths by iterating the offspring variance identity, which enters Lean through `lengthLaw`. The `fork_moment` calculation uses a specified ancestral second moment $m$ and a cross expectation identity supplied by conditional independence below the fork. Lean proves the resulting formula. The construction of the probability space, conditional independence and distribution of the ancestral word come from the model. A letter recoding, such as a balanced partition of a larger alphabet, must satisfy the signed model assumptions separately.

For each pair, the tree theorem takes the paths $L,R$ below the fork and $m>0$. Its input means are $m\,\mathrm{growth}(L)$ and $m\,\mathrm{growth}(R)$ and its cross moment is $m\,\mathrm{signal}(L)\,\mathrm{signal}(R)$. Growth multiplies $m_e$ and signal multiplies $p_e\theta_e$. The proof identifies the normalized cross moment with the exponential of minus the sum of the edge lengths $-\log(p_e\theta_e/\sqrt{m_e})$.

The marginal moment calculation in [Fair.lean](../lean/RelativeBlocks/Fair.lean) uses the stronger condition that the sign sequence is independent and fair given each single-leaf prefix history of positive probability. Here `fairSigns` requires independence across positions and almost sure absolute value one, almost everywhere strong measurability and mean zero at each position. The proof of `fair_history` derives `signModel` and the same fairness conditional on $N=P_1$. The first family's signed sum $X_0$ then has conditional mean zero and conditional moments

$$
\mathbb E[X_0^2\mid N=n]=n,\qquad
\mathbb E[X_0^4\mid N=n]=3n^2-2n.
$$

Summing over length events gives the marginal second moment $a$ and fourth moment $\mathbb E[3N^2-2N]$. The proof uses the finite second moment of $N$ to establish $L^4$ integrability. With the length laws and conditional sign assumptions at both leaves, `pair_law_of_fair` gives `pairLaw` from independent identically distributed family pairs and their stated cross moment.

### From family moments to a measured distance

In [LimitDefs.lean](../lean/RelativeBlocks/LimitDefs.lean), `highProb μ` is a filter on pairs $(k,\omega)$. An event is eventual if its complement has real measure tending to zero. The equivalence `inMeasure_highProb` in [Limit.lean](../lean/RelativeBlocks/Limit.lean) converts convergence to a constant along this filter into Mathlib's `TendstoInMeasure`. Error estimates use outer measure and apply to measurable events as ordinary probability estimates.

For a centered independent family sequence with common second moment $v$ and fourth moments bounded by $F$, the ideal energy at deterministic $b>0$ has mean $kv$ and variance at most

$$
(F+3v^2)\,k\,(k/b+1).
$$

[Converge.lean](../lean/RelativeBlocks/Converge.lean) applies this argument to $X,Z,X+Z$ and obtains the cross sum by polarization. The data-dependent count need not be independent of any of these variables. The proof controls all admissible counts on the grid simultaneously. This also permits the shortest leaf to come from outside the pair being estimated.

The bin count at shortest length $n$ is $2^{\lfloor49\lfloor\log_2 n\rfloor/100\rfloor}$ for $n>0$, with count one at zero. Endpoints are $\lfloor jn_i/b\rfloor$ for the individual length $n_i$. For positive lengths $n_1,n_2$, `inferred` uses the negative natural logarithm of the cosine clipped to $[1/\sqrt{n_1 n_2},1]$. A zero norm gives cosine zero. An empty word in the pair gives distance zero. [Distance.lean](../lean/RelativeBlocks/Distance.lean) proves that the lower endpoint vanishes in probability and that the empty-pair event has vanishing probability. The arithmetic statements concern natural numbers and real numbers. They leave the parser, machine arithmetic, finite precision and experimental results outside Lean.

### Reconstruction

[QuartetDefs.lean](../lean/RelativeBlocks/QuartetDefs.lean) represents the unrooted topology by triples oriented away from a reference leaf $o$. The input `Resolved` specifies split sides that exclude $o$, satisfy laminarity and display a resolution on every triple of distinct leaves away from $o$. Edge weights are bounded below by $r>0$. The input path lengths must agree with the resulting split metric. The pair laws in `triples_consistency` range over all ordered pairs, including diagonal entries. For a diagonal entry, take empty paths and the leaf mean as the fork moment. The formal statement uses `inferred` even on the diagonal. This can give a nonzero value when an empirical energy vanishes. The requirement `apart` means that `readTriples` never needs a diagonal entry, so assigning zero as in the paper gives the same triple relation.

For a displayed triple $xy\mid z$, the exact sum $d(x,y)+d(z,o)$ is smaller than either competing sum by at least $2r$. The separating edge contributes at least that much and compatible edges cannot reduce the gap. With coordinate errors strictly below $r/2$, the inequalities remain strict. This proves the safety implication for `readTriples`. The target of recovery is the full displayed triple relation. Interpreting this relation as a binary tree and constructing a graph or Newick representation are outside that theorem.

The neighbor joining application uses the unordered off-diagonal leaf pairs as the finite index type $J$. Each coordinate gives both symmetric matrix entries and the diagonal is zero. With $r$ the shortest edge length in a positive binary tree, [Atteson's safety theorem](https://doi.org/10.1007/PL00008277) supplies the `atteson` hypothesis. Whenever every coordinate error is strictly less than $r/2$, the reconstruction map returns the true unrooted topology. Lean treats this implication as an input. The proof of `tree_recovery` instantiates the measured distance at each pair and proves that the error probability tends to zero.

## Checking the correspondence

Run the following from `lean/`.

```sh
lake build
lake env lean scripts/Audit.lean
```

[Challenge.lean](../lean/palomar/RelativeBlocks/Challenge.lean) contains the statement placeholders and imports the definitions through `TargetDefs`. [Solution.lean](../lean/palomar/RelativeBlocks/Solution.lean) imports the proofs through `Main`. [Audit.lean](../lean/scripts/Audit.lean) checks every declaration of the library and Solution against the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. Its output `.lake/route_deps.tsv` records the TeX labels and dependencies between proof targets. The theorem parameters above are explicit hypotheses and do not introduce axioms.
