# Formal statement and trust-boundary audit

Status: **source-reviewed draft, uncompiled**. This file distinguishes proved
draft source from mathematical applications, and neither is described as a
completed kernel check.

| Paper content | Lean declaration or boundary |
|---|---|
| Binary connector definition and weight recursion | `Connector`, `Connector.cost` in `Defs.lean` |
| Root/leaf terminal witness definition | `Witness`, with exact leaf set and leaf-count equality |
| Lemma 1: at most `|A|-2` internal sites | `Connector.count_identity`, `branches_card_le`, `Witness.internal_card_le` |
| Every node is terminal or an internal site | `Connector.nodes_eq`, `Witness.sites_subset` |
| Lemma 2: monotonicity and equality | `Connector.cost_mono`, `cost_congr`, `Witness.weight_mono`, `weight_congr` |
| Theorem 3: both Steiner inequalities | `transport_realizes` |
| Chosen protected sites and their cardinality | `protectedSites`, `protected_card_le`, `witnesses_protected`, `protection_subset` |
| Theorem 4: finite reduction in any network class with the pairwise interface | `finite_realization_reduction` |
| `2^r ≤ 2(q+1)` and `3^r ≤ 4(q+1)^2` from the displayed lower bounds | `explicit_table_arithmetic` |
| Ordinary graph Steiner values equal minima of the witness model | Paper's explicit elementary representation argument; not encoded in Lean |
| Pairwise graph sparsifier and its size/length properties | Published KNZ2014 Algorithm 1/Theorem 2.1; exact `PairwiseSparsifier` hypothesis |
| Finite rational LP search, optimum attainment and bit bounds | Paper's algorithmic application using standard LP facts; not encoded in Lean |
| Exact Steiner DP and complexity | Published Dreyfus–Wagner result; not encoded in Lean |
| NP-completeness for the general family allowing `m=2` | Paper interpretation using Althöfer's published pairwise hardness; not encoded in Lean |
| Sharper quadratic path-piece bound | Partial research checkpoint only; excluded from paper theorem claims |

## Why the pairwise input is not the desired conclusion

`PairwiseReduction N M W` says only that:

1. surviving sites of `M` are sites of `N`, and all of `W` survive;
2. pair distances never decrease on surviving sites;
3. pair distances agree on `W`;
4. total length does not increase.

`PairwiseSparsifier` adds the published `|W|+|W|^4` vertex bound and retains an
arbitrary admissible network class. Neither predicate mentions `Witness`,
`Realizes`, a demand family, a Steiner value or the desired protected branch
bound. The new theorem constructs the protected set and proves both necessary
inequalities by induction on literal binary trees.

The pairwise theorem is a function argument, not a Lean axiom. Its application
to graphs is supported by KNZ2014, specifically the *stated construction*, not
an unsupported inference that every graph minor preserves total length or
nonterminal distances. KNZ Section 5, equation (5.1), explicitly confirms the
noncontraction property for this paradigm.

## Source review

The authoring agent compared the paper's theorem statements and inductive
proofs with the source. An independent agent reviewed the pairwise interface
and the recursive transport, and found the need to make BigOperators scope
explicit and instantiate the positive-degree premise in the supplementary
handshaking lemma; both fixes were made. Additional review observations are
recorded in `REVIEW.md` when available.

Static checks confirm exact shared definitions and exact theorem statement
text in Challenge/Solution, no Challenge import from Solution, and zero proof
placeholders or custom axioms in the solution/library. The Challenge has four
intentional target holes, as in the reference layout. No typechecking,
elaboration, kernel validation, `#print axioms`, Comparator, NanoDa or external
Palomar submission has run. The provided audit script is for a future run.

## Supplementary source

`BranchBound.lean` contains the ordinary finite-tree handshaking argument for
branch vertices. It is not imported by the main theorem, whose exact bound is
proved directly from the binary witness syntax. Its presence does not imply
that the unformalized path-union checkpoint has been formalized.
