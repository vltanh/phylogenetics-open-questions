# An open family of blob-tree collisions in pairwise Jukes–Cantor data

**Verification update (2026-12-01): Partial scope preserved.** The pinned build and all 25 original targets pass; con-ron, NanoDa and Lean accept the solution. The enforcing whole-library audit checks 211 public/private declarations using only the standard three axioms. See [current audit and source fidelity](docs/AUDIT.md). The original manuscript/PDF are retained unchanged; their source-creation verification wording is historical.


**Question:** `xu2023.3`, the identifiability of the tree of blobs from distance sets, logDet, and other distances. **Outcome:** an exact negative result for population pairwise sequence data in the nonclock, fixed-edge displayed-tree Jukes–Cantor model, without coalescence.

Two strictly positive binary level-1 networks have different reduced trees of blobs and identical **all six 4 × 4 population pairwise distributions**. One has a four-cycle and a star tree of blobs; the other has a triangle and the bridge split `AD | BC`. Thus every distance computed from a population pair matrix, including logDet, agrees. The failure holds for a **nonempty open set of all nine reduced parameters of the triangle network**. The alternative four-cycle parameters obey special equalities; no generic assertion about source four-cycles is made.

The result is stronger than a failure of a particular reconstruction rule. It gives actual equal-data collisions between distinct targets. The full site-pattern distributions differ: an explicit fourth-order character separates them. It does not establish equality of the joint finite-sample law of empirical pair counts.

## Construction and sharp core criterion

For the triangle, put

\[
f=s[\gamma u+(1-\gamma)kv],\qquad
g=s[\gamma ku+(1-\gamma)v],\qquad F=fg.
\]

The pair coefficient vector, ordered `AB, AC, AD, BC, BD, CD`, is

\[
(abf,acg,ad,bck,bdf,cdg).
\]

If `F > k`, set `U = sqrt(F/k)`, `q = sqrt(k/(2F-k))`. A four-cycle with consecutive shape parameters `q,q,1/2,1/2`, inheritance probability `1/2`, and pendants

\[
aU,\quad bf/(qU),\quad cg/(qU),\quad 2d/(qU)
\]

has exactly that pair vector. Its pendants are interior whenever

\[
a^2F<k,\quad b^2f^2(2F-k)<F,\quad c^2g^2(2F-k)<F,\quad 4d^2(2F-k)<F.
\]

These strict polynomial conditions define a nonempty open set. Every positive core with `F > k` admits sufficiently attenuated pendants satisfying them. Conversely, when `F <= k`, a positive four-cycle cannot match the triangle, in any circular order or hybrid placement: a four-cycle has a unique minimum quartet product, whereas the triangle has tied minima. This is an exact criterion **after allowing additional pendant attenuation**, not a complete description of the overlap at every fixed pendant tuple.

The fourth-order difference is `2abcd(F-k) > 0`. Equal kernels remain equal under common pendant decorations. The usual graph interpretation extends the collision to arbitrarily many taxa; the formal graft theorem states the precise piecewise-kernel identity.

A rational witness has triangle parameters

\[
(k,u,v,s,\gamma,a,b,c,d)
=(1/196,4/5,4/5,175/197,1/2,1/20,1/2,1/2,5/56).
\]

The matching four-cycle has `q=1/7` and four pendants `1/4`. Their common pair vector is
`(1/112, 1/112, 1/224, 1/784, 25/1568, 25/1568)`.

## Files and formal scope

| File | Purpose |
| --- | --- |
| [docs/paper.pdf](docs/paper.pdf), [paper.tex](docs/paper.tex) | Seven-page research draft with explicit network graphs and proofs |
| [lean/PairwiseBlob](lean/PairwiseBlob) | Definitions, literal graph/path/parity certificates, algebra, open set, rational example |
| [COVERAGE.md](COVERAGE.md) | Exact correspondence between numbered paper claims and 25 independent Lean targets |
| [lean/palomar/PairwiseBlob](lean/palomar/PairwiseBlob) | Independent Challenge, Solution, Comparator configuration, v0.4 metadata |
| [lean/scripts/Audit.lean](lean/scripts/Audit.lean) | Prepared complete-library axiom and dependency audit |
| [checks/verify.py](checks/verify.py) | Independent exact probability, graph, rational-family, graft, and symbolic checks |
| [checks/static_audit.py](checks/static_audit.py) | Statement alignment, dependency pins, admissions, metadata, and package integrity checks |
| [RESEARCH.md](RESEARCH.md) | Selection rationale, sources, novelty boundary, and remaining questions |

**Verification status:** the pinned build, all 25 original targets and the 211-declaration enforcing whole-library audit pass. Con-ron, NanoDa and Lean accept the solution. No external registry submission, acceptance or independent human peer review is claimed.

The formal objects include the actual two rooted graphs, all their vertex cuts, both switchings, explicit pair/root paths, and edge-parity products. Standard JC path/character formulas interpret these certificates; a general Markov-process library and arbitrary graph grafting are not formalized. No network-identifiability theorem is assumed.

## Reproduction

From this directory, run:

```sh
python checks/verify.py
python checks/static_audit.py
```

The exact checker uses `fractions.Fraction` for two complete 256-pattern distributions and SymPy for seven polynomial identities. The recorded run checked all 96 pair-matrix entries, 120 rational family members, and 256 pendant-tree graft cases. `checks/results.json` records the result. Dependencies are listed in `checks/requirements.txt`.

The independent Challenge copies the definitions and has no import of the substantive proof library. Solution restates the same 25 targets and applies the corresponding library proofs. `python checks/generate_submission.py` refreshes these statement snapshots and the audit lists without executing Lean. Both Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned, with transitive dependencies in the Lake manifest.

For reproducible compiled review, the executed commands from `lean/` are `lake build` and `lake env lean scripts/Audit.lean`; the Comparator input is `palomar/PairwiseBlob/comparator.json`. Build the paper with two `pdflatex` runs. The supplied PDF was rendered and all pages visually checked.

## What remains open

This addresses the nonclock substitution-distance direction of the catalogue question. Distance sets, nonclock network-coalescent identifiability, and the weakest assumptions restoring positive logDet identifiability remain unresolved here. The result does not contradict the clock-based positive theorem in [Rhodes et al. (2025)](https://doi.org/10.1016/j.aam.2024.102804) or existing generic average-distance results: those use different assumptions or observables.
