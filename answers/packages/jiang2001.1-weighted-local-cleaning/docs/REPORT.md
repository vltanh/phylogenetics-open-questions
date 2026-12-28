# Source and formalization audit

The literal `jiang2001.1` question is **Solved in the literature**. The separate weighted universal-calibration extension is **Claimed**, and its original seven-target proof artifact is **Verified**. Kernel acceptance establishes the stated formal results; it does not establish publication priority or formalize every manuscript construction.

## Historical question and verified literature

Jiang, Kearney and Li’s Section 3 assumes a bound on errors across every tree edge. Section 5, p. 1960, explicitly asks for a method cleaning errors across edges independently. The question is about complete unweighted quartet observations and a guarantee for each true edge regardless of errors elsewhere. It does not request our later weighted universal budget problem. [Original article](https://doi.org/10.1137/S0097539799361683)

Berry’s primary author HDR, Section 4.2, printed pp. 34–35 (PDF pages 36–37), defines local cleaning precisely by independence from the other edges. It gives the optimal strict error bound `(p−1)(q−1)/2` and attributes an `O(n^5)` optimal local edge algorithm to Berry et al., SODA 2000. This directly answers the original question. Della Vedova–Wareham’s primary indexed text, Section 3/Table 1, corroborates the local 2-bounded `O(n^5)` edge result. Its full PDF retrieval failed; this review does not claim a complete downloaded-paper reading. [Berry (2008)](https://www.lirmm.fr/~vberry/Publis/hdr.pdf), [Della Vedova and Wareham (2002)](https://doi.org/10.1093/bioinformatics/18.10.1297)

Hu’s thesis Section 3.2, printed pp. 39–44, already permits three arbitrary nonnegative topology weights on each four-set. Equations (27)–(30) define weighted edge error, observed support and `Best`/`Bestxy`; Theorem 3 proves the recursive observed-table enumeration. A single positive call with zero weight on the alternatives is a special case. Weighted support scoring and weighted HyperCleaning* are therefore prior work. The present extension concerns budgets fixed before any calls are observed and universally safe for every call table. [Hu (2002)](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/1bb28a32-e34f-426a-8760-c7ebcb70bca4/content)

## Exact model and mathematical review

The manuscript nominates a finite explicit collection of splits. Each observed four-set has one resolved call carrying its entire positive integer reliability; missing four-sets contribute nothing. Every nominated edge has its own inclusive integer error budget. There is no independence or stochastic error assumption.

For a crossing pair, demands disagree exactly on observed four-sets taking one label from each of the four intersection cells. A third-topology call fails both demands and is dominated by a single-demand choice. Nonconflicting demands can be met simultaneously. Hence every attainable pair of costs dominates `(z,W−z)` for an attainable subset load `z`, and every such load is realized. The exact interval criterion follows, including zero total observed conflict weight and the integer boundary at equality.

The manuscript’s concrete witness attaches identical rooted subtrees to four arms. Switching the central pairing makes two NNI neighbors. Restrictions using at most three arms agree; one label in each arm gives precisely a conflicting quartet. This verifies the bridge from the abstract load argument to actual call tables and trees without an assumed quartet oracle.

Universal validity forces an output to contain every passing nominee, since each individual split is an edge of some possible true tree. If no incompatible pair passes, sides oriented away from a fixed reference label form a laminar family. Adding singleton and full clusters and attaching each cluster to its least strict superset constructs the least-resolved tree. Suppressing the rooted representation’s degree-two root gives the corresponding unrooted tree. Binary refinement adds permitted edges.

The common threshold minimizes `max(z,W−z)` over attainable loads. Complementing subsets proves the stated half-load formula. Complete unit-weight conflict sets have `W=abcd` and attain every integer load. The extremal cells `(p−1,1,1,q−1)` recover the classical half-product threshold. Strict versus inclusive inequalities and odd totals were checked.

For the hardness construction, four cell sizes `(1,1,1,m)` give one transversal per input item. Assigning weights `2a_i` and equal budgets `sum(a_i)` forces both loads to equal the budget; the original integers partition exactly when the target load is reachable. All other complete-table observations have positive unit weights and no conflicting demand, so they add no obstruction. The table has polynomial size in the binary input. A pair plus its subset is a polynomial ambiguity certificate; the load bit-vector recurrence gives the stated pseudopolynomial upper bound. These are manuscript proofs, not a formal NP-completeness language development in Lean.

## Original contract and formal boundary

Raw PR head `5c0cf1ed40ff7d5104842608b0361bda7249a041` was compared with every original source. All 21 theorem headers in Results, Challenge and Solution are byte-preserved, as are the definitions, proof bodies, shared-definition script, compiler pin, Lake configuration, dependency manifest and canonical Comparator configuration. There is no compiler port, new assumption or changed original target. [Fidelity receipt](../checks/target-fidelity.json)

| Original target | Exact Lean coverage and manuscript correspondence |
| --- | --- |
| `four_cells` | Theorem 1’s Boolean four-cell conflict criterion, by trusted finite decision. |
| `reach_bound` | Induction proves that every subset load lies below total weight. |
| `realize_load` | Theorem 1’s abstract load realization, by the same recursive allocation. |
| `pareto_lower` | Theorem 1’s domination argument, including double failure. |
| `interval_test` | Exact equivalence for abstract `Costs`, `Reach` and `Confused`, using realization and domination. |
| `half_test` | The equality step used in the PARTITION reduction; it does not itself construct the complete quartet table or prove NP-completeness. |
| `compatible_family` | The generic logical equivalence between no bad co-passing pair and no bad pair with a common datum. It does not instantiate splits/observations or prove Buneman’s tree theorem. |

`Costs` is an inductive specification of conflicting-row cost choices, not a concrete tree observation type. Its connection to quartet observations, actual NNI trees and nonconflicting rows is proved in the manuscript. The load results allow natural weights including zero, so the manuscript’s positive weights are a special case. All original assumptions and quantifiers are retained.

The common-radius minimization, concrete tree realization, full universal decoder and bit complexity/hardness results remain manuscript-level arguments. The executable checks cover observed small instances and actual decoded hierarchies. This formalization boundary is explicit; the complete mathematical extension is not reclassified as Partial merely because its original formal contract specifies a smaller core.

## Verification and proof routes

The original pinned full build and all seven target axiom checks passed in coordinator batch 3670. The whole-library audit checks 58 declarations with only `propext`, `Quot.sound` and `Classical.choice`. Actual con-ron accepted 2,772 exported declarations, and NanoDa and the Lean default kernel accepted the same solution run with exit zero. A fresh review replay and source hashes bind this evidence to the unchanged original proof files. [Kernel receipt](../checks/kernel-verification.json)

The route audit follows all seven original proof terms. The five Theorem 1 helpers share one label; the family target is only its stated logical sublemma, and the hardness target is only its stated equal-load sublemma. The radius corollary has no original Lean target. The recorded `hard → pair` dependency is the manuscript’s implicit interval step in its reduction, made explicit by `half_test` invoking `interval_test`; it is not a replacement hardness proof. [Route scope](../checks/route-map.json)

The unchanged independent Python checker passed 2,640 pair/budget comparisons against exhaustive observation-table enumeration, 100 family calibrations, 9,456 decoded hierarchies and 1,364 short partition-radius comparisons. It checks actual displayed split sets. It does not exhaustively verify arbitrary NNI constructions or certify asymptotic bit complexity. [Independent checks](../checks/runtime/independent-checks.txt)

The metadata schema, shared-definition synchronization, original source/header hashes, pinned dependency checkout revisions, Markdown links/tables, every new text file’s whitespace and the rendered PDF are checked separately. The deterministic archive is rebuilt twice and verifies every included member against its source.

## Reader pass, duplication and status

A separate reader pass began with the complete original manuscript, all original target statements and proof bodies, the original Jiang definitions/question, Berry’s full relevant quartet-cleaning section and Hu’s weighted definitions and enumeration proof. It checked the actual model correspondence, cell construction, compatibility tree and complete-table reduction. No false theorem or missing mathematical hypothesis was found.

The bounded catalogue/draft screen found this package and its archived PR 576 provenance copy. Related quartet optimization packages have different objectives. Weighted scoring and historical local cleaning are explicitly credited as prior work. No complete matching published pre-observation indivisible-weight universal-calibration theorem was verified. This is a bounded search, not a global novelty claim. [Source review](../checks/source-review.json)

The recommended catalogue treatment is historical question **Solved / Literature**, with our weighted extension **Claimed** and its artifact **Verified**. Final catalogue edits and publication review belong to the coordinating agent.
