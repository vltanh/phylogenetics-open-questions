# Theoretical research batch — 29 November 2026

Four question directories, each following the `drafts/fischer2025-perfect.3-fixing-taxon-extremum` layout. Selection favored old theoretical questions with an explicit tractable structure and a substantial consequence. Existing draft directories and 20 open pull requests were screened to avoid duplicating active claims.

**All Lean code is a source-reviewed, uncompiled draft.** No kernel verification, axiom audit, Comparator run, NanoDa replay or Palomar submission is claimed. The catalogue's `claimed` status denotes a research claim awaiting review, not a certified solution. `partial` preserves the remaining scope of a broader question.

| Question | Priority and result | Catalogue treatment | Formal boundary |
|---|---|---|---|
| `leclerc1995.5` | Oldest selected problem. Exact reduction from arbitrary continuous ultrametric squared-loss fitting to preserving a fixed star MST; input is a strict metric, its unique MST has spokes 3, other distances lie in [4,5]. Explicit recovery and weighted loss scaling. | Partial: complexity obstruction and characterization; no general efficient optimizer. | Numerical four-point/ultrametric equivalence and reduction are drafted in Lean. Graph realization and the cited continuous NP-hardness premise remain background. |
| `eriksson2004.4` | Uniform proof for every nontrivial broom size n≥3; at least 2(n−2) distinct degree-n generators are required. Includes original duplicate variables and exact fibers. | Claimed resolution, strengthened quantitatively. | Lean proves fiber classification and low-degree move-chain obstructions, including original variables. The classical toric-ideal/Markov-basis bridge is cited separately. |
| `fischer2010.1` | Strict MP/ML conflict for every 0<u<1−1/√2, on five taxa. An eight-site example works at u=1/8. | Claimed resolution. | Actual Markov sum, continuous box maximum, and actual parsimony over all 26 topologies. The uniform theorem proves disjoint optimizer sets; unique ML in the small examples is only independently computed. |
| `fischer2010.2` | Exact likelihood 2^(−N)u^parsimony for 1−1/√2≤u≤1/2, uniformly over binary topologies and alignment lengths. Complete weak-order and optimizer equivalence. | Partial: binary topology class; original question permits multifurcations. | Actual recursive likelihood and minimum cost, normalized region invariant, attained maxima, threshold arithmetic and optimizer equivalence. Arbitrary-degree refinement is not formalized. |

## Parallel work and review

Three research agents developed the tree-fitting, toric and low-cap likelihood packages. The high-cap threshold arose during integration and received separate mathematical and source reviews. Each of the first three packages received an independent agent cross-review. Target statements were checked against both the paper and the independent Challenge/Solution files. Every package records its own evidence and limitations.

The independent checks include 78 compressed and 21 original-variable toric fibers; 32,760 state assignments for graph-derived columns; 256 exact likelihood polynomial identities; exhaustive five-taxon examples; 43,152 high-cap corner messages and 816 exact maxima; and weighted tree-fitting recovery and optimum comparisons. These finite checks detect errors but do not replace a uniform proof or Lean's kernel.

## Established work and next targets

1. **Arbitrary-degree high-cap likelihood:** the mathematical refinement groups opposite singleton Fitch tags first, then ties and remaining majority tags. New edges have probability zero. Both conditional parsimony costs and the Markov sum are preserved. A genuine nary datatype, child-permutation/grouping proof, and dependent parameter transport remain to be formalized. That extension was deferred once it exceeded the short follow-up budget; it is not included as an assumed theorem.
2. **Broom upper bounds:** the degree-n lower obstruction and a linear number of forced grades are established. A complete Markov basis or upper bound on all required generator degrees remains open here.
3. **Prescribed general MSTs:** the equal-spoke star already retains the full difficulty of continuous ultrametric fitting. Exploit special data or topology restrictions for exact algorithms; no unrestricted polynomial-time optimizer is claimed.
4. **Smallest strict-conflict alignments:** the explicit eight-site witness is checked and the uniform family is proved in draft. Minimality over all alignments or parameter caps is not claimed.

Prepared packages include manuscripts, PDFs, pinned Lean projects, independent Palomar challenges, exact matching solutions, comparator policies, official-schema metadata, and source-only verification scripts. Kernel replay and independent expert review remain the next validation steps.
