# Sharp RF-conditioned upper bounds for intermediates, crossings, and losses

**Question:** `eulenstein1998.2` — **Partial**. **Result status:** **Claimed**, pending specialist review.

For rooted binary gene and species trees with the same distinct taxa, let `k = RF/2`.
The draft gives the exact upper envelopes

- `M,C ≤ k(k+3)/2` for original mapping intermediates and crossings;
- `L ≤ k(k+5)/2` for losses;
- for positive `k`, equality in any envelope precisely when the common-cluster decomposition has one disagreement component, its species tree is a caterpillar, and every internal gene node maps to the species root;
- actual labelled witnesses attaining all three envelopes for every `n ≥ k+2`.

LCA images along a gene edge are nested, so equal depths are equivalent to equal image nodes. This justifies the depth-only representation of duplication events.

The proof starts from the concrete identity `M + Q + 2n − 2 = Sackin(S) + E`, where `Q` sums internal gene LCA depths and `E` counts equal-image gene edges. It proves the component bounds and equality conditions from actual trees, then aggregates across common clusters.

## Prior work and scope

The original question is broader than this result. Reconciliation identities, global diameters (including bijective diameters), and the common-cluster framework are prior work. Zheng–Zhang's “logarithmically equivalent” refers to logarithms of scores, not a logarithmic multiplicative factor between raw scores. See [AUDIT.md](AUDIT.md) for the bounded repository/literature audit and precise novelty boundary.

The initial candidate `eulenstein1998.1` is **answered in the literature**: Ma, Li and Zhang's 2000 publisher abstract explicitly says their linear-time duplication-associated loss computation answers the 1998 question. This directory does not claim that as a new solution.

The general RF theorem in Lean takes an explicit `RFDecomposition` certificate. Its fields are actual component trees, their distinct/equal taxa, positive component defects, the RF sum, and score additivity. **No component score bounds are assumed.** The full recursive construction is not formalized in this draft. Zheng–Zhang supply the RF/D/L decomposition framework; the paper gives the elementary path-preservation argument extending it to `M`, and `C` follows from `C=L−D`. A concrete common-pendant split and its iteration are proved in the Lean source.

The formalized component bounds, all component equality cases, explicit RF counts and arbitrary-size witnesses are on concrete tree datatypes and need no decomposition certificate. `L=M+O` and the original crossing identity `C=L−D` are definitions backed by Eulenstein–Mirkin–Vingron; the code does not independently formalize the original annotation or crossing graphs.

## Contents

- `docs/paper.tex`, `docs/paper.pdf`: six-page research draft.
- `lean/RFEnvelopes/`: complete proof-source draft, with no admissions or custom axioms.
- `lean/palomar/RFEnvelopes/`: standalone Challenge, matching Solution, comparator configuration and v0.4 metadata.
- `PAPER_LEAN_MAP.md`: exact statement/proof correspondence and literature boundary.
- `checks/verify.py`, `checks/results.json`: independent finite computations and saved results.
- `checks/audit_sources.py`: source/statement/package checks, without invoking Lean.
- `checks/build_submission.py`: deterministic archive and checksum generation.
- `submission/`: generated Palomar source bundle and SHA-256 manifest.

## Verification status

**Source-reviewed, uncompiled Lean draft.** Compilation, elaboration, kernel checking, Comparator and Nanoda have not been run. Static checks cannot establish that the Lean code compiles. No axiom-use list is claimed before compilation; `lean/scripts/Audit.lean` is supplied for the later check. The seven deliberate `sorry` placeholders are confined to the standalone Challenge.

The independent Python checks passed:

| Check | Scope |
|---|---:|
| Exhaustive ordered tree pairs | 11,260, on 2–5 taxa |
| Deterministic random pairs | 400, on 6–9 taxa |
| Upper witness families | every `k` from 0 to 40 |
| Common-root padding | 3 steps for each witness |
| Decomposition and equality cases | all the above pairs |

Losses are independently computed from the original duplication-associated annotation and compared with the LCA formula. Deep coalescence is independently computed from lineage occupancy. Crossings use the published `C=L−D` identity. Finite checks are evidence, not proof of the infinite theorem.

From this directory, reproduce the completed checks and archive:

```sh
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/audit_sources.py
python checks/build_submission.py
```

The toolchain is pinned to Lean `v4.37.0-rc1` and the template's exact dependency manifest. A future compiler pass can run `lake build` and `lake env lean scripts/Audit.lean` inside `lean/` in a development copy. Comparator must instead run in a separate fresh extraction with no `.lake/` directory, using the supplied JSON; see [SUBMISSION.md](SUBMISSION.md). These are pending validation steps, not completed checks. No Palomar submission has been made.

## Remaining work

This does not settle all relations in the 1998 question. The full score-tuple range at fixed RF, repeated-label/nonbinary extensions, a fully implemented general decomposition proof in Lean, and specialist novelty review remain. Published lower-bound consequences are discussed as background, without claiming a newly formalized lower-witness family.

The package follows `fischer2025-perfect.3-fixing-taxon-extremum` in the repository. It was prepared with AI assistance on 29 November 2026; authorship and submission responsibility should be reviewed by the repository maintainer before external submission.
