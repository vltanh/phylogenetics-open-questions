# Research and formalization notes

Gramm’s dissertation, *Fixed-Parameter Algorithms for the Consensus Analysis of Genomic Data*, pp. 138–139 and 153, §8.4, question 2, uses induced arcs, distinct endpoints and two deletion budgets. A matching may contain crossing arcs in the class he calls CROSSING. The adjacent question .22 requests implementation and experimental evaluation of the nested algorithms. This work addresses .23. Searches of the original catalogue, the PR index, live open and closed PRs for “LAPCS”, “arc-preserving” and the question ID, and primary papers yielded no earlier complete answer to both cases. [Original dissertation](https://d-nb.info/973911271/34)

Theorem 1 of Blin, Jiang and Vialette supplies the nested decision algorithm. Its total-budget formulation is equivalent after normalizing the two budgets to a common target length. Theorem 1 of Marx and Schlotter permits arbitrary arcs with position deletions on one side only. Four-endpoint branching and the reduction for a small cover of crossing pairs are the manuscript’s contributions. [Blin, Jiang and Vialette](https://doi.org/10.1007/978-3-642-34109-0_14) · [Marx and Schlotter](https://www.cs.bme.hu/~dmarx/papers/marx-schlotter-wg2010.pdf)

## Lean correspondence

| Target | Mathematical object or statement |
|---|---|
| `crossing_obstruction` | Every alignment with a nested target omits at least one of the four crossing endpoints. |
| `mixed_correct` | Equivalence of the bounded search to induced arc-preserving alignment, conditional on correctness of a solver on two nested words. |
| `nested_leaf_charge` | Upper bound on the sum of the exponential charges of the nested calls. |
| `choice_count` | At most the total deletion budget plus three choices for an exceptional arc. |
| `cover_reduction` | Exact equivalence of the two-crossing decision to an enumerated family with a nested target and private markers. |

Words have increasing permanent identifiers. The rank of an identifier in its active list corresponds to its current word position. Dropping an identifier restricts all uses of the arc predicate to active positions. Oracle correctness is explicit in the two algorithm statements. Interval optimization for the minimum cover and machine-time accounting are paper proofs. Each of the five library theorems has one `sorry`. The five deliberate Challenge holes are separate.

## Checks performed

The reference search agreed with a separate induced-subword enumeration on 2,542 budget decisions. The minimum-cover calculation agreed with exhaustive submatching search for all 764 matchings on eight positions. Tectonic produced a three-page PDF. Static checks compared library, Challenge and Solution statements, validated Palomar metadata and inspected the module headers. Lean elaboration, kernel checking, axiom audit and Comparator were deferred. OpenAI Codex prepared the proof, implementation and draft Lean statements for the Formal Phylogenetics project. A separate Codex agent checked the branching, displacement interval, marker normalization, nested-subset recurrence and complexity proof against the manuscript. Its budget-order clarification is included in Section 3. Human review is pending.
