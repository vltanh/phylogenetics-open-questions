# A tight interval representation for indel-aware ACS heuristics

**Partial answer to `chockalingam2020.1`.** The selected-anchor interval theorem is AI reviewed and Lean verified.

Chockalingam et al. asked for an insertion/deletion extension of their bidirectional Average Common Substring (ACS) heuristic, highlighting the difficulty of unequal matched lengths. This package supplies that extension and proves a tight characterization of the intervals it represents. It does not establish improved phylogenetic accuracy, evolutionary-distance calibration, or global edit-ACS completeness for sparse anchors.

## Result

For an exact anchor with source position `p`, length `h` and edit budget `k`, let `L[e]` and `R[e]` be the largest source lengths achievable to its left and right with at most `e` ordinary unit edits. The target extension lengths are free. Exactly `k+1` budget splits suffice:

\[
I_e=[p-L_e,\;p+h+R_{k-e}),\qquad 0\le e\le k.
\]

Every candidate has an actual edit transcript. Every feasible alignment through the anchor is contained in one candidate, and every source subinterval of a candidate inherits a contiguous transcript to a target substring. Thus these intervals represent **exactly the source-subinterval closure of all feasible alignments through the selected anchor**. For a family of anchors, take the union of these covers. Its per-start maximum also equals the maximum obtained by suffix trimming; further right truncation cannot increase that maximum. A trimmed interval may no longer contain the anchor. Empty target substrings are permitted.

The number `k+1` is best possible for every `k`: for `X=B^k A B^k`, `Y=A`, the central anchor gives score `k+1` at starts `0,...,k`. Any family of feasible intervals representing those scores must contain every interval `[i,i+k+1)`, even if its intervals need not traverse the anchor.

A prefix-maximum sweep produces all source-start scores. With `A` anchors, the classical bounded-edit frontier method and an ideal linear-time, constant-query LCE index give `O(n+A(k+1)^2)` time and `O(n+A+k)` space, where `n=|X|+|Y|`. The supplied comparison-based Python index instead gives `O(n log^2 n+A(k+1)^2)` time and `O(n log n+A+k)` space. It chooses one longest exact target match per source suffix, so `A=|X|`; retaining all tied occurrences has no such linear bound.

## Run

Only Python's standard library is needed for the algorithm and its checks.

```bash
python3 src/indel_acs.py --x ACGTTACG --y ACGTACG --k 2
python3 src/indel_acs.py sequences.fasta --k 5 --output scores.json
python3 checks/verify.py
python3 checks/benchmark.py
python3 lean/scripts/sync_challenge.py --check
python3 checks/package_submission.py
```

The FASTA command requires exactly two records. JSON contains both directed profiles, rational and floating-point ACS values, lengths and anchor counts. These are source-length scores, not calibrated evolutionary distances. The Python API also accepts an explicit `Iterable[Anchor]` as the fourth argument of `indel_profile`; each anchor is validated against the actual input strings.

## Contents

| Path | Purpose |
|---|---|
| `docs/paper.tex`, `docs/paper.pdf` | Paper and correspondence with the Lean statements |
| `src/indel_acs.py` | Bidirectional edit extension, suffix-array/LCE index, anchor selection and score sweep |
| `lean/IndelACS/Defs.lean` | Literal edit columns, actual substrings, anchors, semantic reaches and profiles |
| `lean/IndelACS/Edit.lean` | Transcript concatenation, source-coordinate cuts and length bounds |
| `lean/IndelACS/Compression.lean` | Attainment, candidate feasibility, exact closure and family equality |
| `lean/IndelACS/Sweep.lean` | Prefix sweep, state count and mismatch inclusion |
| `lean/IndelACS/Sharp.lean` | Infinite sharp family and universal interval lower bound |
| `lean/palomar/IndelACS/` | Independent Challenge, Solution, Comparator configuration and v0.4 metadata |
| `checks/results.json` | Exhaustive independent oracle comparison counts |
| `checks/benchmark_results.json` | Synthetic-indel benchmarks |
| `docs/SOURCE_AUDIT.md` | Source scope, prior algorithms and question-selection audit |
| `docs/VERIFICATION.md` | Completed checks and explicit unverified scope |
| `docs/SUBMISSION.md` | Palomar preparation and verification steps |
| `submission/` | Deterministic, byte-checked submission archive and SHA-256 |

## Verification and formal correspondence

The interval theorem applies to the source-subinterval closure of alignments through a supplied anchor family. The frontier engine, suffix index, Python refinement and tree accuracy lie outside the Lean proof.

The finite verifier compares the frontier against Wagner–Fischer matrices, enumerates anchor endpoints and compares the entire per-start profile. It tests empty inputs, empty anchors, asymmetric overhangs, sharpness and equality at zero budget. The source synchronization check compares the shared definitions and theorem headers. The `frontier_state_count` theorem counts diagonal states.

The library and Solution build with Lean and Mathlib pinned to `v4.37.0-rc1`. The axiom audit permits only `propext`, `Quot.sound` and `Classical.choice`. The Challenge imports Mathlib and contains the deliberate proof placeholders. The Solution imports the proof library independently.

Start in the package directory.

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/AuditAll.lean
lake env lean scripts/Audit.lean
```

The first audit rejects unexpected dependencies throughout the library and Solution. The second lists the axioms of the registered implementation theorems.

Comparator and NanoDa require separate execution with their sandbox prerequisites. From `lean/`, run the following command.

```sh
lake env lake comparator --config=palomar/IndelACS/comparator.json
```

## Prior work and remaining question

The original question is in [Chockalingam et al. (2020)](https://doi.org/10.1186/s12859-020-03738-5). [Thankachan et al. (RECOMB 2018)](https://doi.org/10.1007/978-3-319-89929-9_14) already give exact bounded-edit ACS, and the furthest-reaching diagonal method is classical Landau–Vishkin. This package claims a tight bidirectional interval representation for the selected-anchor heuristic, not either older algorithm. Global anchored-edit chaining uses a different cost model, as detailed in the source audit.

The indel/varying-length computational adaptation is supplied. Whether these scores improve gene-tree reconstruction remains open. This package reports no multiplicative approximation guarantee, no new exact global edit-ACS algorithm, and no Palomar submission or acceptance.
