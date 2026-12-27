# A base-two exact MaxRTC algorithm for boundedly many outgroup types

For `vaniersel2009-uniqueness.3`, let w(ab|c) be the nonnegative integer weight on a rooted triplet, with zero for an absent observation. Suppose the outgroups admit q classes such that, for each pair a,b, the weight is constant as c ranges over members of a single class distinct from a and b. We allow different classes to have entirely different weights on the same pair. Write W for the total weight of the expanded triplet table, and n for the number of labels.

The algorithm finds a smallest such partition and constructs a maximum-weight binary tree. With q fixed and unit observations it uses 2ⁿ poly(n) bit operations and bits of storage. With integer weights the polynomial factor may depend on W. For q=1 the unrestricted choice of pair weights includes Dasgupta's graph hierarchical clustering objective. Each pair a,b contributes its weight times n minus the size of its lowest common ancestor's cluster. Maximizing the sum is equivalent to minimizing Dasgupta's cost. [Dasgupta, §2](https://arxiv.org/pdf/1510.05043)

## Finding the classes

Join c,d in a graph if some a,b outside {c,d} have w(ab|c) different from w(ab|d). A taxon class is admissible exactly when independent. Indeed, for each fixed pair all its admissible outgroups in that class agree pairwise. If the class contains no admissible outgroup for the pair, use coefficient zero.

Find all independent subsets with a one-vertex deletion recurrence. The subset zeta transform of their indicators gives i(S), the number contained in S, including the empty set. For each j in increasing order the Möbius inverse of i(S)ʲ counts ordered covers of S by j independent subsets. Products count selections inside S, and inversion requires their union to equal S. A cover yields a coloring by discarding repeated vertices. Thus the first j admitting a cover of the full set is q. Recover a partition by finding an independent part whose removal leaves a subset coverable with one fewer part. At most q scans of the subset lattice suffice. Counts have O(nq+n) bits, including intermediate signed sums. This is the independent-set covering application of inclusion–exclusion. [Björklund, Husfeldt, and Koivisto, *Set Partitioning via Inclusion–Exclusion*](https://doi.org/10.1137/070683933)

## Scoring and reconstructing the tree

Write h(A) for the q-vector of class counts in A and Pᵢ(A) for the sum over unordered pairs in A of their coefficient for outgroup class i. Each table Pᵢ is a subset zeta transform of the pair weights. Write F(A) for the best tree score on triplets wholly inside A. The score on a split into nonempty disjoint A and B is

    F(A) + F(B) + h(B)·P(A) + h(A)·P(B).

Every displayed triplet at this split has its pair in one child and its outgroup in the other. All remaining contributions belong to the child trees. Maximizing this expression therefore computes F by increasing subset size, starting from singleton score zero.

Fix child profiles u,v. Use b = n+1 and define a table f supported on h(A)=u with entries 2 raised to b times [F(A)+v·P(A)]. Similarly g has entries 2 raised to b times [F(B)+u·P(B)] on h(B)=v. Set entries outside the specified profiles to zero. Multiply the two subset zeta transforms pointwise and apply Möbius inversion. For any S of profile u+v the result equals

    sum over A ∪ B = S, h(A) = u, h(B) = v of f(A)g(B).

The cardinalities imply disjointness. For each score, at most 2ⁿ ordered splits contribute. Its coefficient fits in one base-2ᵇ digit, so the highest occupied digit gives the maximum score on S for these two profiles. Take the maximum over the feasible profile pairs. All child scores used for this computation have smaller cardinality than S. This is a profile-filtered instance of bounded-integer max-sum subset convolution. [Björklund, Husfeldt, Kaski and Koivisto, §§2–3](https://arxiv.org/pdf/cs/0611101)

There are at most (n+1)²ᑫ profile pairs. For each feasible pair the computation takes O(n2ⁿ) integer ring operations plus O(q2ⁿ) operations for encoding and filtering. Every encoded one-child score is at most W, since the other profile can be realized disjointly and all weights are nonnegative. Zeta sums, pointwise products and intermediate signed inverse transforms use O(n(W+1)) bits per integer. Thus the bit time is bounded by 2ⁿ(n+1)²ᑫ poly(n,W+1). The transforms can be discarded after each pair, leaving 2ⁿ poly(n,W+1) space. The implementation builds the profile lists once and scans each ordered size pair only when building its parent layer. To reconstruct one tree, scan submasks at each of its at most n−1 internal vertices until the split attains the stored optimum. The traceback takes at most O(qn2ⁿ) arithmetic operations. For a set of unweighted observations W ≤ 3 times the number of three-element subsets.

## Sources and verification

The question concerns arbitrary triplet inputs. Wu gives the general split recurrence. The [unrestricted draft](../vaniersel2009-uniqueness.4-optimal-weighted-networks/README.md) evaluates each split in constant word operations after preprocessing and retains exponential base three. The outgroup-profile bound applies when the number of classes is bounded independently of the number of labels. For integer weights, the stated bound depends on the total expanded weight. [Original §7, p. 620](https://doi.org/10.1142/S0219720009004308) · [Wu](https://doi.org/10.1023/B:JOCO.0000021936.04215.68)

The unrestricted base-two claim in the withdrawn van Iersel and Mnich preprint uses a crossing factor that depends on the intermediate subset. In equations (14) to (17), fix the parent set \(S=\{a,b,c,d\}\) and the input triplet \(ab\mid c\). Let the function be one on \(\{a,b\}\) and \(\{a,d\}\), and zero elsewhere. There are no disjoint supported pairs whose union is \(S\). In the attempted Möbius inversion, the ordered pair \((\{a,b\},\{a,d\})\) contributes a weight of one at \(X=\{a,b,d\}\) and a weight of \(\alpha\) at \(X=S\), leaving \(\alpha-1\). The other ordered pairs cancel. Fixing the two outgroup profiles in the bounded-class algorithm makes each encoded factor a function of its own child subset. [Preprint, §4](https://arxiv.org/pdf/0901.3299v1) · [Withdrawal notice](https://arxiv.org/abs/0901.3299v2)

Run `python verify.py` from this directory. The tree oracle enumerates rooted binary trees, scores them by displayed clusters, and checks the optimum and leaf set of the returned witness. The partition oracle enumerates all set partitions and checks class compatibility directly. The checker also evaluates the withdrawn transform identity on the explicit counterexample. `optimal_tree(n, weights)` in `optimize.py` accepts a sparse dictionary with keys `(a,b,c)`, where `0 <= a < b < n` and `c` is the distinct outgroup. It returns the optimum and a nested pair of child trees at each internal node.

The [Lean claim map](CLAIM_MAP.md) links the [proofs](lean/OutgroupTypes/Main.lean) and [standalone source archive](palomar-source.zip). Run `lake build` and `lake env lean scripts/Audit.lean` from the pinned `lean` project.

The-Anh Vu-Le directed the research. OpenAI Codex developed the outgroup-class specialization, implementation, checker and Lean package.
