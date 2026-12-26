# Verification record and statement correspondence

## Formal scope

The main paper's new deterministic statements correspond to fourteen declarations in namespace ClosedQuartetsChallenge. All statements concern finite supports or concrete binary-tree quartet semantics. The semantic declarations retain the explicit hypothesis SlimCompatibilityTheorem. The proof of that published theorem, representation bridge, and ASY's random existence proof are not claimed as formalized.

The separate threshold note has Partial formalization and is outside this comparison.

| Main-paper statement | Target |
|---|---|
| Two distinct four-supports cover at least five taxa | four_union_ge_five |
| Exact equivalence between local positive excess and absence of the bad support event | local_slack_iff_no_bad |
| Positive excess implies slimness | slack_implies_slim |
| One quartet on a new support can be adjoined while retaining slimness | insert_slim |
| Twofold coverage and support separation imply positive excess on small subfamilies | source_support_slack |
| A concrete tree cannot display two different resolutions on the same support | displayed_same_support_unique |
| Every new-support topology occurs in a completion | new_support_completion |
| Full semantic closure | slack_closed |
| Closure for every subfamily | slack_all_subsets_closed |
| Local positive excess implies full local closure | local_slack_closed |
| ASY support hypotheses imply full local closure | source_small_closed |
| One bounded-premise sound inference adds nothing | bounded_step_stagnates |
| Any finite chain of bounded-premise sound inferences adds nothing | bounded_chain_stagnates |
| Preserve exact m, k, rational score bound, and family while upgrading the finite source witness | upgrade_source_witness |

## Source review

The support insertion proof separates remainder cardinalities zero, one, and at least two. The full closure proof separates missing candidates with an already present support from candidates on a missing support. It uses actual completions in both branches.

The second-agent review found no concrete defect in the definitions and deterministic proof core. The review was not a Lean execution or a human review. The later local bad-event equivalence and local-closure specialization were reviewed at source level as well.

Static checks verify:

- Definitions copied into the Mathlib-only Challenge are byte-for-byte identical to the canonical definitions.
- All fourteen Challenge/Solution headers match exactly.
- All six semantic targets retain the named background hypothesis.
- Proof files have module/public headers.
- Solution and proof files contain no holes, custom axioms, unsafe declarations, or native evaluation escapes.
- Only the fourteen deliberate Challenge holes remain.

The saved report is checks/static-report.json.

## Exact finite checks

The independent checker builds literal unrooted binary trees by edge subdivision. It computes displayed quartets from graph path lengths, independently of the support criterion. Complete displayed-quartet profiles distinguish the enumerated trees.

| Taxa | Trees | Support families satisfying the criterion | Topology assignments |
|---:|---:|---:|---:|
| 4 | 3 | 2 | 4 |
| 5 | 15 | 6 | 16 |
| 6 | 105 | 61 | 451 |
| 7 | 945 | 1,891 | 43,261 |
| **Total** | **1,068** | **1,960** | **43,732** |

For every assignment, the intersection over all displaying trees is exactly the input set. All three resolutions on every missing support occur in some displaying tree.

Additional exact checks:

- 4,182,018 missing-support completion requests.
- 61,806 support insertions retaining slimness.
- 34,728 comparisons of graph-distance topology against the rooted-cluster distance semantics used in the formal definitions.
- The ordinary-slimness boundary example with two quartets on five taxa.
- Exhaustive sample counting for the companion's finite union bound.

The saved report is checks/results.json. These checks establish finite evidence only. They do not prove the general theorem.

## Pinned Lean build

The integrated project built with Lean/Mathlib `v4.37.0-rc1`. All fourteen Solution targets passed `lake env lean scripts/Audit.lean` with only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce the source and finite checks

From the question directory:

    python lean/scripts/sync_challenge.py
    python checks/static.py
    python checks/verify.py --output checks/results.json

Regeneration changes only the interface, comparator list, and future audit script from canonical definitions and theorem headers. The deterministic proof source remains separately reviewable.

## Future kernel and submission checks

From the lean directory, in the pinned environment:

    lake build
    lake env lean scripts/Audit.lean

Run the pinned Comparator and mandatory Nanoda checks selected by Palomar for the prepared comparator configuration. Do not infer success from these instructions: none of these commands or server checks has been executed for this draft. In particular, the background hypothesis remains a hypothesis even if the axiom audit passes.

## Coordinator packaging checks

The five-page PDF was built twice with pdfLaTeX, checked for unresolved references and overflows, and all pages were visually inspected. The metadata passed the official v0.4 schema and the dependency revisions are pinned. An independent third-agent review checked both the main proof and the supplemental probability argument without finding a substantive mathematical error. These are source/mathematical checks, not Lean kernel verification.
