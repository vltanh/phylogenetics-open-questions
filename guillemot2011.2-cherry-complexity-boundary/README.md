# The complexity jump from one cherry to two in MUL-tree reconstruction

**Result status: Partial.** The draft proves an unrestricted common-anchor characterization and a sharp two-cherry hardness boundary. The catalogue asks for a broader classification of useful structural restrictions, which remains incomplete.

This label records coverage of the catalogue question. The Lean source is reviewed and uncompiled; kernel acceptance, external expert review and Palomar submission remain pending.

**Question:** `guillemot2011.2`, a structural subproblem of SMRT in the tree-characterization family. This package gives an all-size characterization and a sharp hardness boundary. It does not claim to classify all tractable MUL-tree classes.

For a loopless digraph `D = (V,A)`, introduce one new anchor `z` and the triplets

```text
R_D = { zu | v : (u,v) is an arc of D }.
```

The minimum number of leaf duplications in **any** binary MUL tree displaying this profile is `max(1, dichromatic_number(D)) - 1`. Every label is allowed to repeat. Every solution with `d` duplications has a replacement of no greater cost in which only the anchor repeats and there are at most `d + 1` cherries.

It follows that one-duplication feasibility is NP-complete even with at most two cherries. Common-anchor instances also retain the general `N^(1−ε)` inapproximability bound; that claim does not impose a fixed cherry cap. One-cherry trees are caterpillars; their exact ordered-pair encoding transfers the classical minimum-duplication-supersequence / directed-feedback-vertex-set algorithm, giving FPT in the duplication budget. The string equivalence and FPT algorithm are explicitly credited background. The new step removes protected labels from Guillemot–Jansson–Sung's common-anchor construction and proves its sharp structural consequence.

## Contents

- `docs/paper.tex`, `docs/paper.pdf`: manuscript, precise prior-work credit and formal-scope table.
- `docs/SELECTION.md`: question selection, novelty screen and excluded Leclerc route.
- `docs/AUDIT.md`: independent mathematical and source-review record.
- `checks/verify.py`, `checks/verification.json`: reproducible exhaustive check using actual binary trees and leaf-path LCAs.
- `checks/source_audit.py`: copied-definition, target-signature, proof-hole and package audit; never calls Lean.
- `lean/CherryBoundary/`: actual-tree definitions and complete proof source.
- `lean/palomar/CherryBoundary/`: standalone Challenge, Solution, Comparator configuration and `formalization.yaml`.

## Verification status

The mathematical proof and Lean source have undergone agent review. **Lean has not been run.** “Complete proof draft” means that all core theorems and Solution targets have proof terms/tactics and contain no `sorry`, `admit`, new `axiom`, `unsafe`, or `native_decide`. It does not mean that Lean's kernel has accepted the source. The Challenge's nine intentional holes are the submission task. Comparator and the optional axiom-audit module have not been executed.

The independent finite checker passed:

| Check | Scope |
|---|---:|
| Occurrence-labelled binary tree candidates with zero or one duplication of any taxon | 4,830 |
| Nearest-anchor color certificates | 4,830 |
| All loopless digraphs on four nonanchor vertices | 4,096 |
| Coloring-to-tree normal-form constructions | 4,096 |
| Arbitrary triplet profiles on four taxa | 4,096 |
| Complete caterpillar leaf words, lengths 4–7 | 10,224 |

All-shape and two-cherry one-duplication feasibility both equal two-colorability; the one-cherry cases equal the feedback-vertex-set bounds. These finite checks are an independent audit, not a replacement for the uniform proof.

```bash
python3 checks/verify.py
python3 checks/source_audit.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The Lean project pins Lean/Mathlib `v4.37.0-rc1`. Dependencies and build outputs are not bundled. The explicit mathematical targets are the unrestricted common-anchor equivalence, anchor-only normal form, attained minimum correspondence, two-cherry reduction equivalence, and tree/word display and cost bridge. The cited directed-coloring hardness, finite-DAG interpretation of topological ranks, classical string/DFVS optimization and its FPT algorithm remain literature background. No separate full tree-to-word isomorphism formalization or complexity-machine formalization is claimed.

## Authorship and submission

Prepared for The-Anh Vu-Le with OpenAI Codex. No human peer review or original-author endorsement is claimed. The directory follows `fischer2025-perfect.3-fixing-taxon-extremum`: paper in `docs/`, a pinned Lean project, copied Challenge definitions, matching Solution statements, Comparator settings, metadata and an optional axiom audit. It is prepared for review and Palomar submission; no external submission has been made.
