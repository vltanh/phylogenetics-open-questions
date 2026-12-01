# Research and review record

## Selection and throughput

The catalogue was screened for theoretical combinatorics questions, giving
priority to longstanding questions with concrete algorithmic or structural
payoffs. Existing repository material and open PRs were inspected before
allocating work. This question dates to 2012 and has a published exact
recurrence, making a strengthened exact algorithm a tractable target.

This draft concerns the general MinIS objective, not the common-outgroup
subclass treated by existing PR #43. It contributes a different bound and
does not depend on that PR. The companion MinRS result is kept in a separate
question directory and PR.

Other parallel leads were stopped or redirected when the literature or
repository already covered them: the Leclerc tree-fitting lead duplicated
PR #41, and the Gusfield site-consistency lead was resolved by the 2006
Asano–Evans–Uehara–Valiente algorithm. These exclusions prevented duplicate
claims. The parallel work proceeded instead on sunflower decisiveness and
cograph-sandwich uniqueness.

## Literature boundary

Primary sources inspected:

1. Jansson–Lemence–Lingas (2012), DOI `10.1137/100811489`, the original MinIS
   question about minimizing additional rooted triplets.
2. Jansson–Rajaby–Sung (2018), DOI `10.3934/medsci.2018.2.181`, Section 4:
   NP-hardness, the additive root-child recurrence, and O*(4^n) exact time.
3. Semple (2003), DOI `10.1016/S0166-218X(02)00250-0`, the underlying rooted-tree
   characterization.
4. Björklund–Husfeldt–Koivisto (2009), DOI `10.1137/070683933`, weighted
   set partitioning by inclusion–exclusion.

The searched primary literature did not supply a later general O*(3^n)
MinIS bound. This is a draft priority assessment, not a guarantee that no
equivalent result exists. The algebraic method is explicitly credited as
classical; the claim is its application to this phylogenetic objective.

A bounded follow-up search independently found the same baseline in
[Jansson's CPM 2024 Summer School slides](https://www.algo.cce.i.kyoto-u.ac.jp/jj/CPM_2024_Summer_School_JJ_slides.pdf),
dated 20 June 2024: the table on slide 127 still gives
`O(k n^3 + 4^n poly(n))` for minimum-triplet local consensus. This corroborates
the recorded baseline; it does not establish exhaustive publication priority.
The search included the full objective name, MinIS, MinILC, inclusion–exclusion,
and subset convolution. A forward-citation listing was rate-limited, so the
literature search is explicitly incomplete.

## Established result

An exact polynomial identity counts allowed component partitions at a given
bounded cost. With all Aho components retained, `c(S) ≤ |S|` gives a total
state charge at most `3^n`. All relevant costs are bounded by `choose(n,3)`,
so exact coefficient arithmetic has polynomial bit length and degree. The
resulting deterministic algorithm uses O*(3^n) time and O*(2^n) space and
recovers an optimal tree. Subtracting the fixed input size gives the optimum
number of additional triplets.

## Checks and issues resolved

- Direct tree enumeration checked 301 raw-input cases using all 3,020 rooted
  nonbinary trees through six taxa. Feasible triplet sets through four taxa
  were exhaustive; five- and six-taxon inputs were sampled. Incompatible
  inputs and reconstructed witnesses were included.
- General transform checks compared 3,150 subset minima with explicit
  partitions over 300 weighted instances.
- The independent Challenge generator initially split a signature at a
  named argument's `:=`; it was fixed to identify the proof-body delimiter.
  Generated signatures were then inspected in full.
- The source review checked actual polynomial counting, nonnegative weights,
  degree separation, exclusion of a unary root, empty padding, finite work,
  and the boundary between adopted tree theory and the formalized model.
- An independent source reviewer added the full finite padding/unpadding bridge,
  including cost preservation and the at-least-two-child boundary. The reviewer
  also corrected the pinned Mathlib name `Polynomial.finsetSum_coeff`.
- The PDF was rendered and visually inspected on every page.

## Still open

The general approximability question is unchanged. We do not claim an
O*(2^n) algorithm, a matching lower bound, or practical competitiveness at
large `n`; polynomial factors in the exact transform are substantial. Further
work could reduce those factors, use sparse or branch-and-bound evaluation,
study parameterizations, or obtain approximation guarantees. Such work is
not required for the present exact-bound improvement.

The next verification stage is Lean elaboration and kernel replay, followed
by Comparator/NanoDa and specialist review of the tree-theoretic transfer
and novelty. These stages were not run or claimed in this draft.
