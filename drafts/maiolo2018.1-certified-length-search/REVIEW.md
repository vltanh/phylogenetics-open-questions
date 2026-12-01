# Review and validation record

## Mathematical and source review

- The research agent derived the literal two-tip example, then the full `C A^(n−1)` versus `T^(n−1) C` family, model realization, and suffix certificate.
- The coordinating agent independently enumerated the 63 three-letter paths, checked larger literal families, and evaluated root-plus-branch PIP pruning separately. It derived and reviewed the fixed insertion/deletion ratio extension and supplied the corresponding model proof module.
- A separate review agent checked matching injectivity, the endpoint singleton argument, natural-number subtraction in the profile, the literal-path bridge, factorial normalization, positive-rate formulas, suffix bound, and complete-frontier induction. It found a denominator-rewrite issue in the initial `profile_upper` proof; the proof now substitutes the case `p=1` before applying the inequality. An explicit cardinality proof and the zero-length complexity accounting were also clarified.
- The same separate agent supplied a literal-prefix expansion and finite-max regrouping proof. `frontier_scan` now identifies the complete recursive frontier certificate with the maximum over best prefix coefficients at residual states. This closes the mathematical forward-scan identity; it does not assert verified execution or complexity of the Python program.
- The core source APIs were checked against Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, matching the pinned `v4.37.0-rc1` release candidate. The subsequent pinned build and kernel replay are recorded below.
- The source question is interpreted as a proposed unimodality-based stopping guarantee. The example retains a unique global maximum, and no claim about incorrect current ProPIP binary output is made.

## Executed exact checks

`python3 checks/verify.py` passes:

| Check | Count |
|---|---:|
| Literal complete path scores | 18,049 |
| Contrast-family instances | 24 |
| Prescribed-ratio instances | 12 |
| General nonnegative weight matrices | 200 |
| Recursive versus scanned frontier identities | 1,000 |
| Exact suffix inequalities | 53,496 |

The family instances include 15 different patience values. General matrices include zeros and cover both non-strict and strict certificates. Returned paths are independently rescored. The three-letter certified run reaches length 5 and returns `YYMXX`; it safely omits length 6.

`checks/independent_pruning.py` is the coordinating agent's separate implementation. It enumerates all paths at lengths 2–6 and four three-letter contrasts. Its continuous-time calculation uses 80-digit arithmetic and checks 24 observable column intensities to 78 decimal places. The high-precision calculation is diagnostic; the finite pruning formula and rational witness are supported by algebraic proofs.

The final metadata is validated against the bundled official v0.4 schema. Target synchronization, dependency pins, theorem-free definition imports and source admission scans are checked by `lean/scripts/check_sources.py`. Intentional target holes are confined to `Challenge.lean`.

## Artifact review

The six-page paper is built with Tectonic, rendered with Poppler, and visually inspected for clipping, overlap, broken references, and unreadable mathematical notation. The deterministic archive is checked against its manifest and live source bytes. Generated caches and LaTeX intermediates are excluded.

## Pinned formal verification

The pinned Lean build passed all 40 original targets. Comparator accepted them in the Lean and NanoDa kernels. The enforcing audit covered 593 declarations in the proof library and Solution and found only `propext`, `Classical.choice` and `Quot.sound`.

The integration repaired elaboration in the matching, path, profile and suffix arguments. Every original target header and both definition modules retain their original text. The independent Challenge imports the two theorem-free definition modules. This avoids a mismatch between separately elaborated recursive helpers while keeping the exact mathematical definitions shared with Solution.

External submission and human mathematical review remain pending.

The exact Python implementation is independently tested but is not itself a verified refinement of Lean. Arithmetic-operation counts and memory accounting are paper-level implementation arguments. The mathematical stopping certificate is a separate explicit theorem over concrete alignment paths and recurrences.
