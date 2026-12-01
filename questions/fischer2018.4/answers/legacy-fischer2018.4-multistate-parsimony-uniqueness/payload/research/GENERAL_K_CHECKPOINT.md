# Partial research checkpoint: a sharp taxon threshold for large alphabets

**Status: Partial.** This document contains a complete mathematical argument
for the claims stated below. The new graph and counting claims have not been
written as concrete Lean proofs, and priority has not been established. They
are **not** part of the main paper's formally drafted theorem or its Palomar
target declarations. The existing sharp score-two result remains unchanged.

Prepared 29 November 2026 (America/Chicago) as a continuation of question `fischer2018.4`.

## 1. Result and scope

Let `T` be an unrooted binary phylogenetic tree on `n ≥ 4` labelled leaves.
For an integer alphabet size `r ≥ 1`, let `A_k^(r)(T)` contain every labelled
character `f : X → [r]` with unordered unit-cost parsimony score exactly `k`
on `T`, once each. Let

\[
\Delta_{k,r}(T,U)
 =\sum_{f\in A_k^{(r)}(T)}\bigl(\ell(f,U)-k\bigr).
\]

Write `(r)_s = r(r−1)⋯(r−s+1)` for a falling factorial, and `S(k,j)` for a
Stirling number of the second kind. For `k ≥ 2` define

\[
 a_k=\sum_{j=1}^{k-1}(k-j)S(k,j).
\]

The first values are `a₂=1`, `a₃=5`, `a₄=23`, `a₅=109`, and `a₆=544`.
When `n ≥ k+3`, put

\[
 H_{n,k}=\binom{2n-3}{k},\qquad
 g_{n,k}=\binom{n-4}{k-1},\qquad
 R(n,k)=k+1+\left\lfloor\frac{H_{n,k}a_k}{g_{n,k}}\right\rfloor.
\]

### Claim A: uniform recovery for sufficiently large alphabets

For every `k ≥ 2`, `n ≥ k+3`, `r ≥ R(n,k)`, every binary tree `T` is the
unique maximum-parsimony tree for `A_k^(r)(T)`, including when unresolved
competitors are allowed. More precisely, for every distinct binary competitor
`U` and every `r ≥ k+1`,

\[
\begin{split}
\Delta_{k,r}(T,U)
&\ge g_{n,k}(r)_{k+1}
 -H_{n,k}\sum_{s=2}^{k}(k-s+1)S(k,s-1)(r)_s, \tag{1}\\
&\ge (r)_k\bigl[g_{n,k}(r-k)-H_{n,k}a_k\bigr]. \tag{2}
\end{split}
\]

The same bounds hold for an unresolved competitor after choosing any binary
refinement different from `T`.

The threshold is deliberately sufficient, not asserted optimal. For fixed
`k`, it is `O_k(n)`; (1) can give a smaller sufficient alphabet size than the
closed expression `R(n,k)`. In the score-two case the main paper's result
`r ≥ 3, n ≥ 5` is much stronger and should be used instead.

### Claim B: the taxon threshold is sharp

For every `k ≥ 2` and `n=k+2`, the source `T` is a **global maximizer** of the
total parsimony score of `A_k^(r)(T)` for every alphabet size `r`:

\[
\Delta_{k,r}(T,U)\le0
\]

for every phylogenetic competitor `U`. Thus `T` is never a unique
maximum-parsimony optimum in this range. If `r ≥ k`, every distinct binary
competitor satisfies the stronger bound

\[
\Delta_{k,r}(T,U)\le -(r)_k<0. \tag{3}
\]

If `n ≤ k`, the alignment is empty. If `n=k+1`, it consists exactly of
characters assigning distinct states to every leaf; all trees tie.

Together these claims give a sharp threshold `n=k+3` for recovery in the
sufficiently-large-alphabet regime. They do **not** settle arbitrary fixed
alphabets for general `k`, in particular the general DNA case `r=4`.

## 2. Elementary component facts

An extension with `h` changing edges gives `h+1` connected monochromatic
components after those edges are deleted. Consequently a character with `s`
observed states has parsimony at least `s−1`.

Every monochromatic component of a minimum extension contains a leaf. To see
this, suppose a component `C` contains no leaf. It is not the whole tree, so
it has an adjacent component. Reassign all vertices of `C` to that adjacent
component's state. No leaf label changes; no unchanged edge becomes changing;
and at least one boundary edge ceases changing. This contradicts minimality.

For a score-`k` character there are therefore exactly `k+1` leaf-containing
components in a minimum extension. Contracting them gives a tree on `k+1`
vertices, with adjacent components assigned different states. In particular,
the character uses at most `k+1` states.

A second useful bound is independent of topology. If a state occurs on `m`
leaves, assign it to every internal vertex. Only the other `n−m` pendant edges
can change, so

\[
\ell(f,U)\le n-m \qquad\text{for every phylogenetic tree }U. \tag{4}
\]

## 3. Counting all lower-state patterns

Let `N_s(T,k)` be the number of **unlabelled state partitions** with exactly
`s` nonempty blocks and score `k` on `T`. We claim

\[
 N_s(T,k)\le H_{n,k} S(k,s-1). \tag{5}
\]

A binary tree has `2n−3` edges, so there are `H_(n,k)` choices of `k` changing
edges. For any choice, contraction of the components gives a tree `Q` on
`k+1` vertices. A score-`k` partition obtained from a minimum extension is
encoded by that cut set and a partition of `V(Q)` into `s` nonempty independent
sets. The component fact above ensures that each of these state blocks is
observed on a leaf. Multiple encodings of the same leaf partition can only
increase this upper bound.

The number of partitions of the vertices of **any** tree on `k+1` vertices
into `s` nonempty independent sets is `S(k,s−1)`. Here is a full counting
argument. The number of proper colourings with `r` labelled colours is
`r(r−1)^k`: choose the root colour, then independently choose each nonroot
vertex's colour different from its parent's. If `b_s(Q)` counts the unlabelled
proper partitions, the same number is

\[
 r(r-1)^k=\sum_{s=1}^{k+1}b_s(Q)(r)_s.
\]

On the other hand, the ordinary partition-of-fibres identity gives

\[
 (r-1)^k=\sum_{j=0}^{k}S(k,j)(r-1)_j,
\]

so multiplication by `r` gives the same expansion with coefficient
`S(k,s−1)` in front of `(r)_s`. The falling-factorial polynomials have distinct
degrees and leading coefficient one, hence are linearly independent. Their
coefficients agree. This proves the asserted count and then (5).

This also corrects a size claim in the earlier research record. Summing (5)
with its labelled multiplicities yields

\[
 |A_k^{(r)}(T)|\le
 \binom{2n-3}{k}\,r(r-1)^k. \tag{6}
\]

For fixed `k`, this is polynomial in `n` and `r`. In particular the complete
score-two alignment has `O(n²r³)` columns, not exponentially many. The full
unfiltered character space still has `r^n` elements, and (6) is not a
polynomial-time claim when `k` is part of the input without a fixed bound.

## 4. Many distinguishing convex partitions

Distinct binary trees disagree on some quartet. Choose four distinct leaves
`a,b,c,d` so that `T` displays `ab|cd` and `U` displays a different resolution.
Choose an edge `e` of `T` whose split `A|B` has `a,b ∈ A` and `c,d ∈ B`.

For each `(k−1)`-subset `Y` of `X \ {a,b,c,d}`, form

\[
 P_Y=\{\{y\}:y\in Y\}\ \cup\ \{A\setminus Y,B\setminus Y\}.
\]

The last two blocks contain their designated pairs and have size at least two.
Thus this is a partition into exactly `k+1` nonempty blocks. Cutting `e` and
the `k−1` pendant edges incident with `Y` realizes it with `k` changes on `T`;
the state-count lower bound makes the score exactly `k`.

It has score at least `k+1` on `U`. Otherwise an extension with `k` changes
would have exactly one connected component for each of the `k+1` observed
states. The path joining `a,b` and the path joining `c,d` would then belong
to different components and be vertex-disjoint. But on a binary tree this
disjointness is exactly the quartet `ab|cd`, which `U` does not display.

The singleton blocks of `P_Y` recover `Y` exactly. Hence different choices of
`Y` yield different partitions, giving at least

\[
 g_{n,k}=\binom{n-4}{k-1}
\]

distinguishing `(k+1)`-state partitions. Each has `(r)_(k+1)` labelled
realizations. The assumption `n ≥ k+3` is precisely what makes this count
positive while retaining two nonsingleton blocks.

## 5. Proof of recovery and its threshold

Group the alignment's labelled characters by their unlabelled state
partitions. A partition with `s` blocks has `(r)_s` labelled realizations,
and all these realizations have the same scores on both trees.

Partitions with `k+1` states contribute nonnegatively, since every tree needs
at least `k` changes for them. Section 4 supplies at least `g_(n,k)` such
partitions contributing at least one each. A partition with `2 ≤ s ≤ k`
can lose at most `k−s+1`, by the state-count lower bound. Applying (5) to
these possible losses proves (1). No state partition with more than `k+1`
blocks belongs to the source alignment, and a one-block partition has score
zero rather than `k ≥ 2`.

For `r ≥ k+1` and `s ≤ k`, `(r)_s ≤ (r)_k`, while
`(r)_(k+1)=(r)_k(r−k)`. Substitution into (1), with `j=s−1`, proves (2).
The definition of `R(n,k)` guarantees

\[
 g_{n,k}(r-k)>H_{n,k}a_k.
\]

Since `(r)_k>0`, the score difference is strictly positive. An unresolved
competitor has a binary refinement different from `T`, and refinement cannot
increase a character's parsimony score. Applying the binary bound to that
refinement proves the stated extension to all competitors.

For completeness, the linear-in-`n` assertion for fixed `k` follows from

\[
\frac{H_{n,k}}{g_{n,k}}
 =\frac{2n-3}{k}
   \prod_{i=1}^{k-1}\frac{2n-3-i}{n-3-i}
 \le\frac{2n-3}{k}\binom{2k+2}{k-1},
\]

because each product factor decreases with `n`, and its maximum for
`n ≥ k+3` occurs at `n=k+3`.

## 6. Proof of the sharp obstruction

Suppose `n=k+2`. A source-score-`k` character cannot assign a different state
to every leaf, since that would require `n−1=k+1` changes. It repeats a
state, so (4) gives score at most `n−2=k` on every competitor. Every term
in `Δ_(k,r)` is therefore nonpositive.

For a distinct binary competitor `U`, choose a quartet displayed differently
by `T` and `U`, this time writing the resolution displayed by `U` as `ab|cd`.
Give `a,b` one state and `c,d` a second state; give every other leaf a distinct
fresh state. This uses exactly `n−2=k` observed states, so it is available
when `r ≥ k`.

On `U` the two pair-connecting paths are vertex-disjoint, and the singleton
leaf states are disjoint from them, so the partition is convex and has score
`k−1`. On `T` the pair paths intersect, so it is not convex and needs at least
`k` changes. Bound (4) makes that score exactly `k`. Its `(r)_k` labellings
all improve the competitor by one. All remaining source columns contribute
nonpositively, proving (3).

If `n ≤ k`, every character scores at most `n−1<k`, so the alignment is empty.
If `n=k+1`, a repeated state gives score at most `n−2<k` by (4), whereas
all-distinct characters score `n−1=k` on every tree. This proves all claims
in the obstruction range.

## 7. Checks, limitations, and next formal steps

`checks/verify_general_k.py` checks the component-partition counts, spectrum
bounds, positive leading terms, explicit thresholds, and negative boundary
against literal graph/Fitch computations. Its recorded output is
`checks/general_k_results.json`. These bounded computations test the argument;
they do not prove its uniform statements.

The recorded run passed 850,905 Fitch partition evaluations on 1,068 graph
trees. It checked 41,344 distinct ordered tree pairs: all pairs on four through
six taxa and 32 deterministic source trees against all 945 seven-taxon trees.
There were 112,674 positive leading-coefficient checks, 461,844 coefficient-loss
bounds, and 300 exact large-integer gap evaluations at the sufficient threshold
and one above it. Independently, all 1,441 labelled quotient trees on two
through six vertices satisfied the proper-partition/Stirling counts.

A concrete DNA obstruction appears already at `n=6,k=3,r=4`, where the JSON
record supplies two literal graph trees with score-gap polynomial

\[
 -3(r)_2-7(r)_3+6(r)_4.
\]

At `r=4` this is `−60`. Thus replacing the sufficient alphabet condition by
the bare requirement `r≥k+1` would be false, even at `n=k+3`. This example is
outside the original binary conjecture's `k<n/4` range and is not represented
as a counterexample to that conjecture.

The coordinating agent independently reviewed the complete mathematical
argument and found no gap in the component reduction, quotient-colouring
count, witness construction, alphabet bound, unresolved refinement, or sharp
obstruction. This is an independent agent review, not human peer review,
priority verification, or Lean elaboration/kernel verification.

The complete mathematical argument above uses standard tree/quartet
representation facts. Its genuinely new combinatorial bridges are **not**
yet discharged in the Lean library:

1. The general minimum-extension component count, leaf-containing component
   lemma, and quotient-tree encoding for every `k`.
2. The literal finite quotient-colouring count and the resulting source
   partition bound (5).
3. Construction and injectivity of all `P_Y`, plus their distinct-tree score
   separation for arbitrary `k`.
4. Reindexing the full labelled alignment into falling-factorial state classes
   and deriving (1) from those concrete classes.
5. The topology-independent bound (4) and the general sharp obstruction.

A scalar inequality assuming the entire spectrum bound and positive witness
count would not formalize these new steps. No such substitute is presented as
a proof of Claim A. The main formal paper remains limited to its aligned
score-two result. The general fixed-alphabet problem, particularly `r=4` for
arbitrary `k`, remains unresolved here.

An alternative sparse route was identified but not pursued: the singleton
ternary characters for two selected taxa encode the two leaf-deleted trees.
The conjectured exact gluing condition is that those taxa have distance at
least four, with `2(n−4)` characters sufficient. Its relationship to existing
leaf-reconstruction and perfect-phylogeny literature needs separate checking;
no new theorem or algorithm is claimed for it in this checkpoint.

## 8. Source and priority screen

- [Fischer (2019), original question](https://arxiv.org/pdf/1808.07098),
  discussion on preprint page 23 / published page 136: calls for a mathematical
  treatment of nonbinary data, especially DNA/RNA. This is the original
  direction pursued here.
- [Wilde and Fischer (2026)](https://doi.org/10.1007/s00026-026-00848-4):
  characterizes equality of binary `A_k` alignments and explicitly separates
  that identifiability issue from global MP optimality.
- [Fischer, Kelk and Vazquez Alferez (2026)](https://doi.org/10.1016/j.tcs.2026.116057):
  bounds the number of states needed to attain maximum parsimony distance;
  this concerns an extremal single character, rather than the total score of
  a complete source-score-`k` alignment.

Targeted searches on 29 November 2026 (America/Chicago) did not locate the all-`k` large-alphabet
threshold or the uniform `n=k+2` worst-source statement. This is a limited
source screen, not a verified novelty or priority claim. Source authors have
not been contacted.
