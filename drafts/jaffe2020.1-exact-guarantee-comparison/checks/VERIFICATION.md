# Verification record

## Performed

- Direct inspection of primary Jaffe source assumptions, both Theorem 4.9 branches, and the Section 6 question.
- Independent mathematical derivation by the coordinating agent of the exact inner and outer radii, the universal reverse obstruction, and the pendant-edge realization.
- Source inspection against Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, including the genuine Euclidean matrix norm APIs, Euclidean basis/squared norm APIs, finite sums, logarithms, and real powers.
- Paper-to-source review of all main results; the manuscript gives the declaration map. Recursive branch/tree definitions coincide between manuscript and formal model.
- Successful LaTeX build with no remaining overfull/underfull box or warning messages. All six PDF pages visually inspected by the coordinating agent. Reviewed PDF SHA-256: `743ae840aeeb0eb24fb2a37b041714552d4d13886a9d1aad76f7e61645b73466`.
- Independent adjacency-list/path-product checker, re-run by the coordinating agent. Exact `Fraction` arithmetic covers 84 trees, 9,732 path entries, 84 cherry bounds, 522 row bounds, and 9,732 pendant-scaling identities. Numerical spectral checks cover 13,056 interval-box vertices, 77 positive one-pair witnesses, and 84 strict upper witnesses. `results.json` separates exact and numerical results.
- Static absence checks for admissions and project axioms outside Challenge; exact generated definition/signature equality; Comparator target consistency; YAML validation against the bundled official v0.4 schema; archive/checksum consistency. See `static-results.json` and reproduction commands.

## Not performed

No Lean compilation or elaboration; no kernel verification; no transitive axiom inspection; no Comparator run; no NanoDa run; no Palomar upload or acceptance. `Audit.lean`, the pinned project, and Comparator configuration are preparation artifacts for those steps. The metadata omits a purported actual-axiom list because that list has not been measured. Standard permitted axioms in the comparator configuration are only a policy.

The term “source-reviewed” means mathematical review, theorem-by-theorem paper alignment, API/source inspection, and static checks. It does not certify that Lean will elaborate every line without repair. No independent human review is claimed.

## Independent Challenge and signature fidelity

`sync_palomar.py` copies `Defs.lean` exactly into Challenge, retaining the canonical names but importing only Mathlib. In a separate compilation environment, Solution imports the substantive development and states the same 18 target signatures. The generator extracts every target type from the proof file, preventing transcription drift. Challenge and Solution must not be imported together. The 18 target holes in Challenge are intentional; no proof development depends on Challenge.

## Reproduction

Run `python checks/verify.py`, `python checks/static_check.py`, and `python lean/scripts/sync_palomar.py --check` from the question directory. Build the PDF with `latexmk -pdf -halt-on-error -interaction=nonstopmode -cd docs/paper.tex`. Generate the deterministic archive using `python checks/package.py`, then verify `submission.sha256` and `MANIFEST.sha256` with `sha256sum -c`.

`checks/formalization-v0.4.schema.json` is the self-contained official schema from [mathlib-initiative/formalization.yaml](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json). It is bundled so the static metadata check needs no network.
