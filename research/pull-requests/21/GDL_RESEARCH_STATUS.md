# GDL research status and priorities

Research snapshot: 29 November 2026. The drafts below are proposed results with
machine-checked mathematical statements and explicit model boundaries. Their
catalogue rows are claimed, not marked solved. No independent human review or
Palomar acceptance is claimed.

## Completed packages

| Question | Priority and result | Remaining boundary |
| --- | --- | --- |
| `doyon2008.2` | Long-standing arbitrary-anchor neighborhood task: exact distance profiles, counts, and productive explicit-map enumeration. | The source already proves the shortest-path metric; adjacent-output/CAT edit traversal is not supplied. |
| `doyon2009.1` | Long-standing counting task with algorithmic value: exact cost distributions and the full joint duplication/loss profile, supporting arbitrary weighted budgets. | The original finite no-stem species-cell model; the resource analysis is a paper proof, outside Lean. |
| `legried2023.10` | Evaluate the actual three-species survival-conditioned collision expectation, including analytic endpoints and certified tails. | No CTMC construction, arbitrary-test-function formula, or uniform-sampling time inverse. |
| `legried2023.6` | Derive the complete pooled rooted-triple spectrum and exact known-rate time inverse from an explicit count experiment. | Partial progress: original uniformly sampled inverse and full unrooted-quartet analysis remain open. |
| `sanchez2024.1` | Fixed binary PLR triangle counterexamples for every original weight, including strictly positive pairwise distances. | The original reconciliation class permits redundant duplication labels; no narrower least-resolved claim. |
| `sanchez2024.2` | Exact PLR diameters for arbitrary fixed multiplicities, fixed species tree and total gene count, and fixed species/gene counts when path weight is at least label weight; binary attainments and a sharp cutoff. | The label-dominant diameter remains open. |

The concrete source, proof correspondence, reproducible commands, and status of
submission checks are recorded separately in each question directory. This
keeps a failed or pending infrastructure check distinct from native Lean
verification and from review of the biological model.

All six packages have accepted clean sandboxed Comparator reports, including
statement equality, permitted-axiom checks, Lean and NanoDa kernels. All 62
submission targets passed. Complete reports and the exact checked commit
provenance are retained inside the corresponding directories. The final
formalization metadata validates against the official v0.4 schema and lists
the three standard Lean axioms explicitly; deliberate Challenge placeholders
are excluded from the completed proof-development sorry counts, as specified
by that schema.

## Routes deliberately not claimed

The initial variable-rate/ASTRAL-multi consistency route was dropped after
checking the existing consistency result of [Legried, Molloy, Warnow and Roch
(2021)](https://doi.org/10.1089/cmb.2020.0424). The new pooled package treats an
explicit spectrum and inverse; it does not claim that consistency theorem.

Balanced- and caterpillar-quartet moment expressions were investigated, but
this batch does not certify their bridge to actual sampled genealogy counts.
Those calculations are not promoted to paper theorems or catalogue solutions.

The survival-conditioned inverse in `legried2023.5` remains open. A pooled
inverse cannot replace its nonlinear, survival-conditioned observation law.
The new draft is cross-linked there solely as related partial progress.

The next three candidates below retain their open/unclaimed status. A model
and novelty gate comes before a proof campaign; an unsuccessful gate should
produce a precise remaining question, then free the worker for another task.

# Next work and stopping conditions

**29 November 2026.** Short prioritization review, not a novelty certification or a claim. All three primary rows below are currently `open`, theoretical, and unclaimed in `questions.tsv`. These three candidate rows were left unchanged. Prioritize the first gate before starting Lean or a paper; stop if it exposes an already-solved model or only a routine restatement.

## 1. `doyon2008.3` — non-binary reconciliation counting and exploration

**Priority:** strongest near-term reuse of our concrete count/grammar infrastructure; the repeated 2009 row is the same research direction, not a second deliverable. The original conclusion explicitly requests non-binary gene trees, species trees, or both; the journal successor retains the request. [Original, §6](https://www.cecm.sfu.ca/~cchauve/Publications/RCG08b.pdf); [2009 successor, §6](https://www.cecm.sfu.ca/~cchauve/Publications/JCB_RCG08_2.pdf).

**Intended payoff:** one model-correct algorithm covering arbitrary arities, with exact counts and duplicate-free enumeration; ideally a sharp tractable/parameterized boundary for soft resolutions. This would cover uncertain or multifurcating inputs rather than another binary special case.

**First gate:** specify hard versus soft polytomies and prove an exact local characterization of valid events. At a speciation, merely placing every gene child strictly below the parent can allow two children into the same species daughter branch. Determine the necessary daughter-branch occupancy constraint, then prove a bijection between actual histories and local production choices. For soft polytomies, decide whether outputs distinguish binary resolutions or identify histories after contraction, and prevent counting the same history through several resolutions.

**Risk/stop rule:** replacing a binary product by an arbitrary product is not sufficient biological or novelty justification. Existing non-binary reconciliation optimization is substantial; explicitly compare Vernot's model and later resolution algorithms before claiming the broader task. A hard-polytomy-only result must be labelled as such.

## 2. `vernot2008.2` — complexity of exact non-binary loss inference

**Priority:** the clearest old algorithm-versus-hardness question, with a practical consequence for large species polytomies. The original paper formally defines Non-Binary Loss Inference, gives an exact algorithm exponential in maximum polytomy degree, and explicitly leaves the necessity of exponential time open. [Primary paper, §§5.2 and 8](https://pmc.ncbi.nlm.nih.gov/articles/PMC3205801/).

**Intended payoff:** either a polynomial algorithm for the exact combined-loss model or a faithful hardness reduction. An improved algorithm for arbitrary polytomy degree would remove its principal worst-case bottleneck.

**First gate:** isolate one Polytomy Connected Component and restate its exact subset-state recurrence as an independent optimization problem. Prove that the restatement preserves both loss duplication below gene duplications and combination of sibling-species losses. Then test whether the residual subset has a polynomial sufficient statistic; if it does not, seek a reduction using a single PCC with unbounded degree.

**Risk/stop rule:** do not reannounce the existing bounded-degree algorithm as an FPT discovery. Nearby hardness results for choosing a binary species refinement or minimizing duplication-plus-loss do not automatically settle this loss-only, conditional-duplication model. A first literature/model-equivalence audit is mandatory; this brief review does not certify that no later paper settled it.

## 3. `wu2011.1` — faster succinct enumeration of nearly optimal duplication reconciliations

**Priority:** narrower than a new stochastic model and supported by an explicit obstruction in the original paper. Wu and Zhang already obtain O(m times number of outputs); their boundary can be m times larger than the desired set, and one move can invalidate many eligible successors. [Primary paper, enumeration section immediately before Conclusions](https://link.springer.com/article/10.1186/1471-2105-12-S9-S7).

**Intended payoff:** polynomial preprocessing plus sublinear amortized overhead per succinct edit/output, preferably constant amortized time. Our new O(m)-delay explicit-map grammar does not improve their stated asymptotic target.

**First gate:** use their vertex-homomorphism model and duplication conditions (D-i)/(D-ii), not Doyon's edge-event model. Seek a successor data structure partitioned by duplication-cost increment and preorder eligibility, with the global remaining-budget threshold applied lazily. Prove an amortized update bound even when one move makes an entire large class ineligible. If this still scans m candidates per output, the central barrier remains.

**Risk/stop rule:** explicit copies of m-entry maps inherently cost O(m). State the succinct output model before any complexity claim; suppressing out-of-budget states alone is not an improvement.

## Deferred stochastic extensions

I would not move `legried2023.5` ahead of these older gates yet: our explicit survival-conditioned collision formula supplies evaluation, but the original known-rate, uniformly sampled inverse still needs injectivity with the correct simultaneous dependence of count-law and survival parameters on the branch length. The pooled inverse proves no such injectivity. Gene-tree estimation error is a further separate obligation.

The unrooted-quartet continuation of `legried2023.6` is an internal follow-up to a row now marked `claimed`, not a new unclaimed candidate. Its first real gate remains the genealogy-to-count bridge for both balanced and caterpillar species shapes; existing quartet consistency is not a new result. Keep it available if the older candidates fail their semantic or novelty gates, but do not outrank them merely because the pooled-triple algebra is already verified.
