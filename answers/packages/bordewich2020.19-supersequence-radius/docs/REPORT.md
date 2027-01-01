# Formal scope of the edit distance algorithms

## Words, budgets and witnesses

The [Challenge](../lean/palomar/EditRadius/Challenge.lean) uses words of type `List Nat`. The predicate `Path n s t` admits alignments of cost at most $n$ with a unit charge for each gap or unequal pair. The theorem `lev_iff` identifies this predicate with the inequality $d(s,t)\le n$. The paper proves that this cost equals the least number of individual edits. An alphabet is a finite set of symbols. The input index type is finite, so equal words at different indices contribute separately.

The [Solution](../lean/palomar/EditRadius/Solution.lean) imports the proof library independently of the Challenge. The comparison statements for centers use an arbitrary length predicate. For the algorithms the predicate accepts all lengths or one given length. A finite set of tried anchors has size greater than the allowed number of failures. When every row can be discarded, the length decision is immediate for the predicates in the paper.

The `transfers` hypothesis of the auxiliary search lemma is proved in `anchor_transfers` from the greedy partition and `transfer_distance`. The shortest script in the latter theorem describes the source of the comparison. A trial need only be legal and have the same profile and the required keys. The terminal equivalences `center_iff` and `center_alphabet` take the input words and budgets directly. The work bound sums the numbers of distinct visited key sets for each profile and anchor. The tree bound counting paths follows by the depth and branching calculation in the article.

The direct insertion search, its decision and witness theorems, and the geometric sum bound belong to the library namespace `EditRadius.Insertion`. The comparator tests insertion feasibility through `supersequence_search` and the direct obstruction theorem through `insertion_obstruction`. The deletion counterpart is `subsequence_search`. Theorem B uses ordinary subfamilies of indices, so copies can be removed individually. The formal lower bound excludes all candidate words regardless of their alphabet or length.

## Encoding a graph

The graph reduction uses an ordered selection of vertices. Theorem `clique_iff` relates it to the existence of a clique of the required cardinality when adjacency is symmetric and irreflexive. The increasing matching formulation and its word encoding are connected by `matching_distance` for any injective coding. The reductions use a bijection between the disjoint union of symbol types and the natural numbers. Equality of letters is the only operation on this alphabet. In a finite instance one can number the used symbols consecutively and project unused symbols to one used symbol without increasing costs. The matching argument covers candidates containing arbitrary symbols.

The word-level sum and failure thresholds are `costBound` and `omissions`. The graph predicate is equivalent to meeting the sum bound even when the witness is required to have radius at most $k+1$. The radius result applies to every global sum minimizer. Distinctness and the diameter witness use $k\ge 2$. The article gives the polynomial encoding, handles trivial graph inputs and invokes the parameterized completeness of Clique.

## Finding a global median

Given a diameter upper bound $d$, `find_median` proves that `medCandidates` at radius $2d$ contains a word in the alphabet minimizing the sum over all words. The proof constructs the description of an optimal script, the simultaneous alignment cuts and the inequalities for placements. The weights may be any witnesses of `rule`. The integer construction and its product law prove existence without a rounding oracle.

The Lean definitions use one coordinate per slot. A fixed or prescribed slot has empty auxiliary output and period word `[0]`, followed by its actual output. At fixed values of the other exponents, setting this exponent to zero cannot increase the sum of the auxiliary distance and the penalty. Deleting the extra symbols costs at most the reduction in penalty. The scalar rounding inequality at zero forces its product factor to be supported at zero. The auxiliary words may use letters outside the input alphabet. The candidate words use only the specified alphabet.

A state reached on an infeasible placement can contribute the empty word. Completeness follows along the feasible states, and taking the minimum over all recorded words cannot improve on the unrestricted optimum. The theorem `median_nodes` bounds distinct candidate words and the sum of visited states over templates.

## Scope of verification

The search definitions use classical choice for shortest scripts, sample indices, trials and weights. The article gives algorithms for these choices, bounds the cost per step and derives the asymptotic time estimates. The sublist result is an existence theorem in Lean with a construction analyzed in the article. The finite Python checks do not enter the proof.

The [proof guide](../CLAIM_MAP.md), [paper dependencies](paper_routes.tsv) and [dependency comparison](route_differences.tsv) specify the correspondence. The [reproduction commands](../README.md) cover signature checks, the library axiom audit, Comparator, Lean, Nanoda, verified Con-Ron and module replay. Only the Challenge contains unanswered statement templates. The library and Solution use only `propext`, `Classical.choice` and `Quot.sound`.
