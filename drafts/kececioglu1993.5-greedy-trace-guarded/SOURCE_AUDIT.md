# Source audit and remaining problem

## Primary question

John Kececioglu, *The maximum weight trace problem in multiple sequence
alignment*, CPM 1993, LNCS 684, pp. 106–119.
[DOI](https://doi.org/10.1007/BFb0029800).
[Author-hosted scan](https://www2.cs.arizona.edu/~kece/Research/papers/K93a.pdf).

The author-hosted scan was rendered and inspected, including printed pp.
108–110 (definitions and input promise), 112–116 (branch and greedy bound), and
118 (the approximation question). OCR was used as an aid and checked against
the rendered pages.

The following distinctions control the claim:

1. The general definition allows arbitrary proposed position matches.
2. Page 109 names **pairwise alignment graphs**, where every pair of rows is
   already a pairwise trace, and confines the developed exact algorithm to that
   class. Our guarded family is outside that promise.
3. The original relation on sequence positions is **immediate** precedence.
   The source-supercomponent restriction can therefore differ from global
   minimum-loss choice. Ignoring it invalidated our first proposed answer.
4. Section 4.2 describes choosing the column losing the least immediate weight,
   but does not fully spell out every free-character cut-network convention.
   The theorem formalizes the explicit loss criterion, not uninspected code.

## Established

For the precisely specified rule on general alignment graphs, the guarded
family has optimum `max(2n+4,8)` and every complete greedy run has score 8.
The proof covers arbitrary `n`, uses only three rows, positive integer weights
in `{1,2,4}`, and unique choices. Exposed frontier connectivity removes the
source-component issue along these runs.

## Rejected and parked

The unguarded pairwise family has global-greedy score 4, but the literal
source-component restriction avoids the bad execution (the exact audit
confirms this for `n=1,…,12`). It is not a counterexample to the original
promised algorithm. Helper-row attempts to enforce connectivity either let
zero-cost helpers disappear or add retained guard weight that destroys the
unbounded ratio. No claim is made that these attempts exhaust all repairs.

## Still open here

- A guarantee or counterexample for the source-restricted heuristic on
  **pairwise alignment graphs**, with a fully specified cut-network convention.
- A constant-factor algorithm for general maximum weight trace.
- Guarantees for other “simple variants.”

## Later primary source checked

Paul Zaharias, Vladimir Smirnov, and Tandy Warnow,
*Large-Scale Multiple Sequence Alignment and the Maximum Weight Trace
Alignment Merging Problem*, online 2022,
[DOI](https://doi.org/10.1109/TCBB.2022.3191848).
This establishes continued use of the optimization framework, not priority for
our counterexample and not a hardness result for approximation.

Targeted searches found no exact predecessor for this family. That is not an
exhaustive novelty certificate; the paper presents a research draft.
