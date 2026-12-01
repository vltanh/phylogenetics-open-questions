# Fixed-radius gene-tree correction remains hard

**Status: Claimed.** Proposed resolution of catalogue question `gorecki2012-simultaneous.1`, pending independent human review. The pinned Lean build, all seventeen target axiom audits and Comparator checks with both Lean and NanoDa kernels pass.

For every fixed correction radius `k ≥ 0`, including `k = 1`, species-tree inference from unrooted multicopy gene trees remains NP-complete under unit duplication–loss cost when each gene tree may undergo at most `k` NNIs and then be rooted optimally. Every internal gene-tree edge may be eligible. Pure duplication has the same paper-level complexity consequence. Parameterization by correction radius alone is para-NP-hard.

## Main construction

Join `R` copies of each rooted source gene tree into one unrooted input tree. For every species tree, its optimally rooted cost is exactly `R` times the original rooted cost plus `R−1`. A single unrooted NNI changes the optimum rooting cost by at most `B = 3(2s−1)`, where `s` is the species count, independently of the number of gene copies.

For `p` source trees, set `E = pkB`, `R = E+2`, and `A = p(R−1)`. The corrected amplified optimum lies in `[RF+A−E, RF+A]`. Thus the reduction preserves decision thresholds, exactly decodes every species tree's original integer score by a ceiling, and sends every optimal corrected species tree to an optimal source species tree. It introduces no new species. This is stronger than a decision-only hardness construction and applies to restricted correction policies containing the unchanged tree.

The intended model is the original repeated-label model. Singly labelled input hardness is not asserted.

## Deliverables

| Deliverable | Location |
|---|---|
| Draft manuscript | `docs/paper.pdf`, `docs/paper.tex` |
| Original question, priority and novelty screen | `QUESTION.md` |
| Statement-by-statement alignment and formal boundary | `PROOF_CORRESPONDENCE.md` |
| Six Lean source modules | `lean/FixedRadiusHardness/` |
| Seventeen exact Challenge/Solution targets | `lean/palomar/FixedRadiusHardness/` |
| Pinned Lean/Mathlib and Comparator configuration | `lean/` |
| Graph-based reference implementation | `checks/solver.py` |
| Independent finite checks and report | `checks/verify.py`, `checks/results.json` |
| Source and metadata audit | `checks/audit.py` |
| Deterministic source archive | `submission.zip` |
| Submission instructions | `SUBMISSION.md` |

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. Only this question directory is changed.

## Verification

The independent checker passed 7,938 amplification instances, 24,606 explicit graph-edge rootings, 3,680 NNI comparisons, 18 radius-two states, 91,616 threshold/rounding cases and three complete positive-radius reductions. It includes repeated labels, missing species, zero costs and unequal rational weights. It scores graph rootings directly and does not invoke the amplification lemma to obtain its reference values.

All 82 original library theorem statements retain their mathematical scope; one target now explicitly annotates `S' : Species A` so Lean can infer its domain. The reserved name `local` is escaped as `«local»`, and the independent targets disambiguate `Tree`. Definition bodies and all seventeen target names are preserved. An exhaustive audit of all 367 project/Solution declarations finds only `propext`, `Quot.sound` and `Classical.choice`. The separate Challenge contains seventeen intentional holes. Exact statement generation, the official v0.4 metadata schema and admission checks pass. See `checks/verification.json` for the recorded checks and `lean/scripts/FullAudit.lean` for the complete axiom audit.

The 2012 primary source asks about the same per-gene correction and free-rooting model. A renewed source, literature and repository screen found no other answer to this fixed-radius question. The result remains **Claimed**. Conventional complexity accounting, the published rooted NP-hardness theorem and the pure-duplication consequence are stated separately from the finite Lean results. Specialist human review and external submission remain pending.

Run the checks from this directory with `python3 checks/verify.py`, then `python3 checks/audit.py`. Rebuild the source archive with `python3 checks/package.py`.
