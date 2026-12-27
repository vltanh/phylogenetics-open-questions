# Mathematical, source and release audit

## Primary-source grounding

The paper and QUESTION.md distinguish the original duplication-only graph gadget, the 2016/2018 reconciliation-cost question, later segmental hardness, and Zuckerman's external coloring lower bound. The proof establishes the almost-linear barrier in the number of genes with full sampling. The exact decision and optimum-recovery results derived separately from this construction are in PR #522.

## Mathematical review

1. The two anchor families force the exact old/dummy root split for every valid full candidate. No candidate normal form is assumed.
2. Stretching preserves prefix comparability and duplication labels. The exact local cost change sums to K times the number of maximal pure-side clades.
3. The actual dummy restriction has two losses. Its joining duplication contributes one. The constant three is computed from literal paths.
4. Each side frontier is an independent-set partition of graph vertices. The source constructs a proper coloring function.
5. Every proper coloring yields actual finite class trees with disjoint genes, a valid skeleton and complete coverage. Witness existence is proved, not postulated.
6. Literal restriction and unordered child-swap equivalence carry arbitrary candidates to the completion used by the cost identity.
7. The cost lower bound applies to every candidate. The upper bound constructs a feasible witness. The transfer uses comparison with every feasible output and does not assume a separately defined optimum.
8. The reduction has exactly 2m+2K genes, all sampled once from distinct species. K is polynomial, and balanced species halves give the logarithmic height needed for the near-linear gene count.

The producing agent and parent independently reviewed the mathematics. A separate FastMulRFS research agent reviewed all thirteen Lean modules and relevant pinned Mathlib APIs. A contradiction branch and a cast-lemma reference were corrected during review. The parent-generated paper was reread by the producing agent; anchor choices and a declaration name were synchronized.

## Reference computation

The independent executable uses conventional nested binary trees and an LCA-based duplication/loss calculation. It passed 5,196 exact anchor-split equivalences, 2,883 cost identities, 2,410 frontier-coloring checks, 130 coloring witnesses and 11 exhaustive small-graph optimum-gap checks. The union of triplet labels is checked to cover every gene. Results are in checks/results.json.

These finite checks are supporting evidence. They do not prove asymptotic hardness or replace the general tree proofs.

## Formal and release scope

There are 116 library theorems in thirteen modules and eleven exact standalone targets. The Challenge imports only definitions. The library and Solution contain no proof admissions or custom axioms. Official v0.4 metadata and statement synchronization are checked by checks/audit.py.

The actual input-forest semantics, cost formula, construction and extraction are developed in source. Standard binary-tree triplet determination, balanced-tree asymptotics, polynomial-time accounting and Zuckerman's hardness theorem remain explicitly external to the formal draft. The pinned build and axiom audit passed all 152 declared library definitions and theorems, including 116 theorems. The default Lean kernel accepted all eleven Palomar Comparator targets. The shipped configuration enables NanoDa.

The PDF was rebuilt from the current source. The deterministic archive is checked byte for byte against the source and includes integrity manifests. No external submission or acceptance is claimed. Human review and final specialist priority confirmation remain pending.


## Explicit result status

The result is marked **Claimed** in the README, question record and paper. The finite engine received proof-body repairs in six modules for the pinned toolchain, with its definitions and theorem signatures preserved. Generated Challenge and Solution statements qualify the intended tree type. An additional exhaustive computation checked the transfer factor on 233,976 compatible tree/graph cases across all 135,135 old-gene trees and all 64 labelled graphs on four vertices.
