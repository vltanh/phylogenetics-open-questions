# A unique most similar supertree can contradict unanimous rooted triplets

**Question:** `wilkinson2007.2`, the remaining most similar supertree (MSS) part. **Result:** a three-tree counterexample with a unique conflicting optimum, plus the exact cone of input weights preserving that optimum.

The inputs are binary rooted trees on six ingroup taxa, with one common outgroup. Every input displays `01|2`; the unique MSS optimum displays `02|1`. Its unnormalized Manhattan path-difference score is **54**, and every different topology scores at least **56**, including multifurcating candidates. Taking the strict consensus of the optima preserves the conflicting triplet.

This is a draft claim addressing the catalogue's question, with an explicit source-access limitation: the full 2007 question paper was inaccessible in this session. The objective was checked against the author-hosted CLANN manual and the full 2016 Manhattan path-difference paper. See [source audit and selection ledger](docs/sources.md).

## Deliverables

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Semantic definitions](lean/MSSPareto/Defs.lean), [finite certificate](lean/MSSPareto/Certificate.lean), [main results](lean/MSSPareto/Main.lean), and [exact weight cone](lean/MSSPareto/Weights.lean).
- [Independent Challenge](lean/palomar/MSSPareto/Challenge.lean), [Solution](lean/palomar/MSSPareto/Solution.lean), [Comparator configuration](lean/palomar/MSSPareto/comparator.json), and [v0.4 metadata](lean/palomar/MSSPareto/formalization.yaml).
- [Verification report](docs/verification.md), [submission instructions](SUBMISSION.md), and [Palomar submission archive](submission/palomar-submission.zip).

## Stronger characterization

Let `a,b,c` weight the three inputs in the order printed in the paper. The displayed conflicting topology is optimal **if and only if**

\[
4a+11b-12c\geq0,\qquad -3a+6b-2c\geq0,\qquad
-11a+9b+3c\geq0,\qquad 2a-4b+3c\geq0.
\]

It is the unique topology optimum exactly when all four inequalities are strict. Equal weights lie in the interior. Four explicit competing trees certify necessity; two exact integer identities and a finite cover certify sufficiency for all candidates. The result holds for real weights; positive weights give the usual interpretation.

Deleting all outgroup-pair terms also leaves the same unique optimum, now with score **36** and every other topology scoring at least **38**. This variant retains the ingroup root and its incident edges.

## Proof scope and verification

The semantic tree model is an arbitrary valid binary refinement with an independent retain/contract flag on every internal edge. Structural induction, using finite initialization and join-closure certificates, covers every such presentation. Ordinary multifurcating trees admit these presentations. The proof therefore does not rely on assuming completeness of an opaque list or restricting candidates to binary trees.

**Completed:** exact Python score and cone checks, independent graph enumeration with BFS distances, source review, matching Challenge/Solution definitions and signatures, placeholder audit, metadata-schema validation, and PDF rendering/visual inspection. The independent enumeration finds 945 binary trees and 2,752 trees after contractions; the finite cover has 2,752 full-mask rows.

**Not run:** Lean compilation, Lean kernel verification, Comparator or NanoDa. The user requested a draft without compilation. Every proof body is present, and the draft uses `decide +kernel` for finite arithmetic; source inspection is not a substitute for executing Lean. Eight intentional placeholders occur only in `Challenge.lean`. The paper makes the same distinction.

## Reproduction

From this directory:

```sh
python checks/verify.py
python checks/independent_graph_audit.py
python lean/scripts/check_alignment.py
python checks/check_package.py
```

`checks/verify.py --write` regenerates the explicit Lean table and exact report. `lean/scripts/check_alignment.py --write` regenerates the independent Challenge and Solution wrappers from canonical source signatures. Neither command compiles Lean.

For a later formal verification run, the Lean project is under `lean/`, pinned to Lean and Mathlib `v4.37.0-rc1` with an immutable dependency manifest:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Comparator should then use `palomar/MSSPareto/comparator.json`; NanoDa is enabled there. See [SUBMISSION.md](SUBMISSION.md) for archive scope and remaining execution steps. No external submission has been made.

No minimum-taxon claim, classification of every failing profile, or continuous branch-length result is asserted. Duplication-only GTP's previously published answer is credited in the source ledger and is not claimed as new.
