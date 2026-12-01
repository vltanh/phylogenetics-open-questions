# Paper–Lean correspondence

**Status: complete proof source, independently agent-reviewed, uncompiled.**
This map is a statement and proof audit; it does not certify Lean elaboration.
The substantive namespace is `HDPermutation`. The 27 independent Palomar
interfaces have the same names in `HDPermutationChallenge`.

## Numbered results and testing argument

| Paper | Lean declarations | Scope and proof correspondence |
| --- | --- | --- |
| Proposition 2.1: known site classes | `stratified_likelihood_invariant` | Reindexes the product of full-column laws by any permutation preserving the given stratum map. The leaf-pattern law may have arbitrary dependence between taxa. The interpretation of that law as a tree substitution model is explanatory background. |
| Lemma 2.2: finite upper ranks | `rank_card_bound`, `upperRank_positive` | Uses the minimum score in the rejection set; inclusive ties give at most k rejected indices and every observation counts itself. |
| Section 2: exact test | `exact_group_probability_bound` | Proves the rejection-probability bound from nonnegative normalized weights and the actual null symmetry `weight (g • x) = weight x`. Symmetry of rejection masses is derived using action/reindexing bijections, not assumed. |
| Section 2: fixed-B Monte Carlo | `plus_one_rank_formula`, `monte_carlo_probability_bound` | The score vector contains the observed score followed by B actual group draws. Its rank is one plus the inclusive exceedance count. A weight-preserving rebase derives exchangeability, and the probability denominator is exactly `card G ^ B`. |
| Lemma 3.1: gap-aware automaton | `automaton_correct`, `gap_transparent`, `column_memory_card` | The three-state run equals a separately defined adjacent-HD predicate on the degapped word. Supporting `run_spec` supplies the induction invariant. A gap leaves the state unchanged; r row memories have cardinality `3 ^ r`. |
| Theorem 3.2: grouped recurrence | `grouped_correct`, `mem_labelOrders_full_iff`, `grouped_eq_sum_permutations` | Groups distinct labelled choices by their type multiplicity. The labeled recursion is explicitly proved equal to a sum over the ordinary `List.permutations` sample space. It is not merely compared with another unexplained recurrence. |
| Theorem 3.2: literal HD terminal statistic | `finishOrder_column_apply`, `permuted_row_spec` | Folding column transitions reads precisely the row obtained from the actual ordered labels, and its seen-state predicate equals HD after removing gaps. Any terminal function of the seen rows, including the supplied scan statistics, can be used in the generic recurrence. |
| Theorem 3.2: denominator | `grouped_stratified_total`, `stratified_permutations_card` | The number of permitted labelled orders is the product of the factorials of stratum sizes. The schedule and labels are required to have the same stratum counts; the factorial identity is derived, not assumed. |
| Theorem 3.2: state/type/transition bounds | `state_box_card`, `column_type_card`, `tagged_column_type_card`, `candidate_transition_card` | Exact finite-type cardinalities for the count box, three-state memories, four-letter compressed columns, site-class tags and candidate transitions. Memoization and conventional integer bit-cost consequences are paper-level algorithm analysis. |
| Theorem 4.1: literal arc encoding | `arcRow_h_iff`, `arcRow_d_iff`, `encoded_hit_iff`, `motifScore_eq`, `motifScore_le`, `maximal_score_iff`, `tailCount_eq_hamiltonian` | Uses actual H/D/A rows and actual permutations. An arc row contains HD exactly when that arc is consecutive; the score is the arc/intersection cardinality; the maximum characterizes a Hamiltonian order. Tail count equals Hamiltonian count with no multiplicative factor. |
| Corollary 4.2: complexity consequence | `tailCount_eq_hamiltonian` plus external source/background | The literal count-preserving identity is formalized. Bosboom et al., Theorem 3.2, the NP/#P definitions, polynomial certificate accounting, and the sparse-degree deduction are paper-level cited consequences. No formal NP/#P theorem or source-hardness axiom is claimed. |

The probability declarations cover every integer attainable significance level,
`k / card G` or `k / (B+1)`. The paper's bound at a real level α follows by
rounding `αN` down to an integer. That elementary floor step is not a separate
Lean declaration. The group-action convention can use inverse column indexing;
the product-law lemma is valid for every permitted permutation, including its
inverse. Neither convention changes the uniform permutation sample space.

## Definitions and legitimate assumptions

`Defs.lean` defines the finite alphabet, the automaton, independent `HasHD`
word specification, exhaustive and grouped counts, finite upper ranks, product
likelihood and literal graph encoding. The marked definition block in
`Orders.lean` defines actual ordered label lists, their gate-aware value,
folded state, fixed stratum schedule and schedule multiplicities. The marked
block in `Randomization.lean` defines the actual score experiments.

The Challenge imports **Mathlib only** and copies these definitions verbatim.
It does not import or reuse a solved project theorem. The Solution imports
`HDPermutation.Main` and applies each corresponding proved library declaration.
`lean/scripts/sync_submission.py --check` compares the definition text, every
target interface, the proof wrappers, the Comparator target list and the source
axiom-audit script. There are no definition holes.

The principal hypotheses have direct input/model meanings:

- Nonnegative normalized finite weights and group invariance specify the null.
  They do not presuppose equal rejection probabilities or the desired test bound.
- `hcounts` says that the fixed stratum schedule and the available labels have
  the same counts. It does not presuppose any permutation count or factorial.
- The graph has no loops, and its vertex order is duplicate-free. In the final
  count theorem the witness is a permutation of `Fin (n+1)`, so it covers all
  vertices automatically. The paper's nonempty n-vertex notation is a rename.
- The generic terminal acceptance function is natural-valued. Tail counting
  specializes it to zero/one; arbitrary rational scan comparisons are encoded
  by the corresponding acceptance predicate.

`HamiltonianOrder` alone checks the consecutive arcs of a list. It is not
asserted to imply distinctness or vertex coverage for arbitrary lists. Those
properties are supplied by the nodup hypothesis and, in the counting theorem,
by the genuine permutation witness. This avoids hiding graph semantics in a
renamed arbitrary predicate.

## Explicit boundaries

The sparse source graphs have three incident arcs at each vertex and indegree
and outdegree at most two. Under the literal encoder this gives three non-A
entries per column, at most two H and at most two D, and one H/D pair per row.
The row-symbol identities appear in Lean; the source graph class and degree
bookkeeping are stated in the paper, not represented as a second formal graph
library. The row count `3n/2` follows from total degree. The exact top-tail
identity is sufficient for the cited classical hardness transfer.

The formal bound counts a finite candidate state/transition set; it does not
verify the running time of a particular compiler or Python interpreter.
The Python bit-mask implementation represents each row by seen, pending H, or
clear, and independent finite checks compare it against literal strings and
labelled permutations. It is not extracted from Lean. Its optional marginal
centering uses the same one-row dynamic program, so no extra unformalized
inclusion–exclusion formula is required by the paper or solver.

No theorem infers an appropriate null symmetry from an uncertain alignment,
an estimated ancestor, a dependent indel process or a claim of neutrality
alone. No theorem establishes hardness specifically for the observed-score
threshold, strong familywise control in mixed-null scans, adaptive-stopping
Monte Carlo validity or biological power. These remain outside this **Partial**
result.
