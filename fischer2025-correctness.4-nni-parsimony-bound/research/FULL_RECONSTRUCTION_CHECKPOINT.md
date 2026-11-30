# Full reconstruction and recognition by one-cherry recursion

**Status: Partial research checkpoint.** This is a complete mathematical
algorithm argument with an executable implementation and finite checks. Its
structural graph steps are **not** standalone Lean theorems, and it is outside
the existing draft paper and Palomar target list. The existing paper and target
files are unchanged. No claim of a new injectivity theorem is made.

## Result and scope

Let `k >= 1` and `n >= 2k+5`. Given a list `A` of `L` binary characters on
`n` labelled taxa, the procedure below either rejects it or returns the unique
unrooted binary phylogenetic tree `T` for which

`A = A<=k(T) = {f : parsimony_score(T,f) <= k}`.

Each character is supplied exactly once, with both complements present.
Completeness is **checked by the recognition certificate**, not trusted as an
input promise. The procedure rejects duplicate columns, malformed words,
incorrect cardinality, and missing complements. A purported input below the
stated leaf threshold is outside the interface's supported regime.

For a correctly sized input, valid or invalid, the procedure uses
`O(n^2 L)` elementary operations in the usual integer-counter/word model.
With ordinary `O(log L)`-bit correlation-counter arithmetic, a conservative
bound for the principal computation is `O(n^2 L log L)` bit operations.
This is polynomial in the **explicit alignment size**, not a claim that
the complete alignment is polynomial in `n` for variable `k`.

Implementation: [`../checks/reconstruct.py`](../checks/reconstruct.py).
Dedicated checker: [`../checks/reconstruct_verify.py`](../checks/reconstruct_verify.py).
Receipt: [`../checks/reconstruction-verification.json`](../checks/reconstruction-verification.json).

## Prior work and the precise algorithmic contribution

Qian, Wu, and Xie, [*Phylogenetic tree reconstruction from split systems of
bounded parsimony scores*](https://math.sjtu.edu.cn/faculty/ykwu/data/Paper/split202507.pdf),
Theorem 1.2, already prove that cumulative split systems determine the tree
at `n >= 2k+5`; their statement also covers nonbinary trees. Their Lemma 3.2
gives the cherry-minor reduction, and Theorem 3.12 recognizes cherries using
paired VC dimension. None of these conclusions is claimed as new here.

Section 7, “Recursive reconstruction and computational complexity,” proposes
recognizing all cherries, recursively reconstructing every cherry minor, and
amalgamating those minors. It expressly asks for efficient paired-VC tests,
amalgamation, reuse of repeated recursive subproblems, and an analysis in both
`|X|` and the explicit split-system size `|S|` (manuscript lines 897–916).

The present checkpoint combines the paper's explicit correlation statistic
with **one** recursively reconstructed cherry minor and tests its linearly
many attachment positions against the supplied alignment. The histogram
identity turns one-sided membership into an exact recognition certificate.
Complement closure yields geometric input shrinkage and removes a factor of
`k` from the immediate level-by-level bound. This implementation and bound
are not stated in the inspected Qian–Wu–Xie discussion. This focused comparison
does not constitute a comprehensive novelty certificate for all literature.

The algorithm is restricted to binary trees and cumulative binary characters.
It does not implement the nonbinary or exact-layer input variants also
discussed by Qian–Wu–Xie. An explicitly listed unordered split system can be
converted to this input by taking both binary orientations and including the
two constants exactly once, deduplicating any already supplied trivial split.
This changes size only by a constant factor.

## Algorithm

At each recursive call let the current parameters be `(n,k,A)`.

1. Check binary word lengths, distinctness, complement closure, and the
   tree-independent complete-cutoff cardinality `L=C(n,k)` below.
2. If `k=1`, reconstruct the tree from its compatible edge splits. Orient
   each nonconstant split away from a fixed anchor taxon; the resulting
   clusters form a laminar hierarchy. Connect each cluster to its smallest
   proper supercluster and connect the anchor to the full remaining cluster.
   Reject incompatible or nonbinary hierarchies. Verify every input
   character has score at most one on the result, then return it.
3. For every pair `{a,b}`, compute

   `C_A(a,b) = number of columns agreeing at a,b - number disagreeing`.

   Choose the first pair having the cherry value

   `2^(k+1) * binom(n-2-k,k)`.

   Reject if no such pair exists.
4. Retain exactly the columns with `a=0,b=1`, delete those two coordinates,
   and recursively reconstruct the resulting alignment with cutoff `k-1`.
   If the recursive recognition rejects, reject the original input.
5. For each edge of the returned minor, subdivide that edge, attach a new
   parent of leaves `a,b`, and evaluate every original input character on
   this candidate. Keep precisely those candidates whose scores are all
   at most `k`. Return the unique passing candidate; reject if none passes.
   More than one passing candidate is rejected as an inconsistency; the
   theorem below proves that this cannot occur in the stated regime.

There are `2(n-2)-3 = 2n-7` candidate edges. The code emits the labelled
tree in Newick and edge-list form, plus a trace of recursion sizes, chosen
cherries, candidate counts, and membership evaluations. Nonnegative internal
leaf indices are rendered as 1-based labels; negative integers identify
internal vertices in the edge list.

## Histogram cardinality

Write `P_m(x)` for the path independence polynomial with activity `2x`, so

`[x^j] P_m(x) = 2^j * binom(m+1-j,j)`.

The existing source theorem `NNIParsimony.tree_score_generating` gives the
complete binary-character generating polynomial on an `n`-leaf tree:

`2 P_(n-2)(x) + 2x P_(n-3)(x)`.

Rooting an unrooted binary tree on an edge does not change its parsimony
scores. Hence the expected cardinality used by the implementation is

`C(n,k) = sum_(j=0)^k [2^(j+1) binom(n-1-j,j)
                      + 1_(j>=1) 2^j binom(n-1-j,j-1)]`.

In particular, `C(n,1)=4n-4`. The binomial coefficient is zero when its lower
argument is outside the ordinary range. Only parameters in the stated
reconstruction regime are used by the implementation.

## Correctness proof

### Acceptance is a certificate, even for arbitrary input

Every returned graph is a binary tree on exactly the supplied labels. Every
input character has been checked to have score at most `k` on that graph.
Thus `A` is a subset of its complete cutoff. Distinctness and the histogram
cardinality give equal finite cardinalities, so containment is equality.
The input therefore really is a complete cutoff. By Qian–Wu–Xie Theorem 1.2,
no other tree on these labels has the same cutoff in the stated regime.

This argument does not assume that the intermediate cherry guess or input
alignment was valid. They are needed for completeness of the search, not
for the final acceptance certificate.

### Every genuine complete cutoff is accepted

Proceed by induction on `k`. For `k=1`, the nonconstant input characters are
exactly the two orientations of the tree's edge splits. The standard
compatible-split hierarchy construction therefore returns the generating
tree. It has the required binary degrees and passes every membership check.

For `k>=2`, the existing correlation calculation shows that, when
`n>=2k+3`, a pair attains the displayed cherry value exactly when it is a
cherry. A binary tree has a cherry, so Step 3 chooses a genuine one.

Let `T'` be the minor obtained by deleting its leaves `a,b`, deleting their
now-unlabelled pendant parent, and suppressing the resulting degree-two
vertex. For every character `g` on the remaining leaves, the exact identity is

`score_T(g extended by a=0,b=1) = 1 + score_T'(g)`.

Indeed, conditional on either state at the cherry parent, its two pendant
edges cost exactly one. That parent's state can agree with its attachment
vertex, so its third edge introduces no additional cost. Suppressing the
degree-two attachment vertex preserves the minimum cost along its remaining
two-edge path. Equivalently, the opposite-state cherry has Fitch root set
`{0,1}` and contributes exactly one change.

The restriction in Step 4 is therefore a bijection onto `A<=(k-1)(T')`:
each restricted character has exactly one extension with the prescribed
states `a=0,b=1`. Moreover,

`n-2 >= 2(k-1)+5`.

The inductive hypothesis returns exactly `T'`. The original tree `T` occurs
among Step 5's edge attachments: deleting a cherry from a binary tree removes
its pendant parent and suppresses its degree-two attachment vertex, and the
inverse operation subdivides the corresponding minor edge. Thus at least one
candidate passes. Acceptance and uniqueness, already proved above, force
that candidate to be exactly `T`.

This proves both recognition directions. The recursive implementation needs
neither all-cherry minors nor a separate cherry-minor amalgamation routine.

## Running time and integer model

Let `(n_i,L_i)` be the parameters at depth `i`. Complement validation gives
an injection from the selected `a=0,b=1` columns into the disjoint
`a=1,b=0` columns. Hence `2 L_(i+1) <= L_i` for **any** input that survives
the validation at that level, including an invalid input. There are at most
`k-1` nonbase calls and `n_i<=n`.

At one level:

- Correlations take `O(n_i^2 L_i)` additions or subtractions.
- There are `O(n_i)` attachment candidates. A fixed candidate's Fitch
  traversal costs `O(n_i)` per character, giving `O(n_i^2 L_i)` total;
  early rejection only saves work.
- Restriction and word checks take `O(n_i L_i)` character work. The executable
  sorts the words and uses binary search for complements: its deterministic
  comparison bound is `O(n_i L_i log L_i)`, which is `O(n_i^2 L_i)` since
  distinct binary words satisfy `log_2 L_i <= n_i`.
- At `k=1`, there are `2n_i-3` clusters. Pairwise compatibility and selecting
  minimal superclusters use `O(n_i^3)` elementary set work in a direct
  implementation, absorbed by `O(n_i^2 L_i)` because `L_i=4n_i-4`.

Summing gives

`sum_i O(n_i^2 L_i) <= O(n^2 L) * sum_i 2^(-i) = O(n^2 L)`.

This operation count treats integer counters as words; correlation integers
have magnitude at most `L_i`. Charging `O(log L)` bit work per such update
gives the conservative `O(n^2 L log L)` bound. Scores fit in `O(log n)` bits,
and correctly sized inputs have `L>=4n-4`. The direct binomial computation
uses polynomially many operations on integers bounded by the expected
cutoff count. Incorrectly sized inputs stop at this preliminary check.
Python sets/dictionaries in graph and hierarchy bookkeeping use their usual
expected lookup costs; the recognition argument does not rely on hashing.
An array/bit-vector implementation gives the same elementary bound without
that implementation convention.

## Formal correspondence and exact limitation

The existing Lean source derives the total histogram from literal Fitch
recursion and proves the endpoint correlation formula and coefficient
inequality in `Correlation.lean`. Those are reusable algebraic ingredients.

The following structural correspondences are used in the mathematical
argument but have **not** been proved in a concrete labelled graph
representation in the current Lean project:

- rooting an unrooted tree without altering scores and identifying its
  endpoint path with the formal Fitch spine;
- restriction of a labelled cherry and the exact one-change score identity;
- reconstruction of a labelled tree from its compatible split hierarchy;
- the inverse relationship between cherry deletion and minor edge attachment;
- the Qian–Wu–Xie cumulative injectivity theorem.

No interface field, axiom, or assumed success bound has been added to the Lean
code to conceal those steps. The Python checks support the executable and
small graph instances; they do not replace the uniform mathematical proof
or supply kernel verification. This checkpoint should not be described as
a completed Palomar theorem bundle until the structural development exists.

## Reproduction

```sh
python3 checks/reconstruct.py alignment.txt --score 3
python3 checks/reconstruct_verify.py
```

The checker exhausts all 945 labelled seven-leaf trees and all unlabelled
shapes from seven through eleven leaves, using an independent graph Fitch
evaluator and comparing complete edge-split signatures. Deterministic samples
at thirteen and fifteen leaves exercise cutoffs four and five. Relabelling
tests change the selected cherry and attachment order. One hundred correctly
sized, complement-closed seven-leaf impostors are checked against the complete
945-tree oracle, and malformed-input cases exercise the front-end checks.
Exact counts and the outcome are recorded in the linked JSON receipt.
