# A tight interval representation for indel-aware ACS heuristics

**Question:** `chockalingam2020.1`

**Status: Partial.** The scoped exact interval theorem is **Claimed**.

**Date:** November 29, 2026.

**Proof status:** Complete, independently source-reviewed Lean draft. Lean compilation, kernel verification, Comparator and NanoDa have not been run.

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
| `docs/paper.tex`, `docs/paper.pdf` | Draft paper with five numbered results and an exact formal-coverage table |
| `src/indel_acs.py` | Bidirectional edit extension, suffix-array/LCE index, anchor selection and score sweep |
| `lean/IndelACS/Defs.lean` | Literal edit columns, actual substrings, anchors, semantic reaches and profiles |
| `lean/IndelACS/Edit.lean` | Transcript concatenation, source-coordinate cuts and length bounds |
| `lean/IndelACS/Compression.lean` | Attainment, candidate feasibility, exact closure and family equality |
| `lean/IndelACS/Sweep.lean` | Prefix sweep, state count and mismatch inclusion |
| `lean/IndelACS/Sharp.lean` | Infinite sharp family and universal interval lower bound |
| `lean/palomar/IndelACS/` | Independent Challenge, Solution, 20-target Comparator configuration and v0.4 metadata |
| `checks/results.json` | Exhaustive independent oracle comparison counts |
| `checks/benchmark_results.json` | Six deterministic synthetic-indel runs; no tree-accuracy claim |
| `docs/SOURCE_AUDIT.md` | Source scope, prior algorithms and question-selection audit |
| `docs/VERIFICATION.md` | Completed checks and explicit unverified scope |
| `docs/SUBMISSION.md` | Palomar preparation and verification steps |
| `submission/` | Deterministic, byte-checked submission archive and SHA-256 |

## Verification and formal correspondence

The exhaustive verifier uses independent Wagner--Fischer matrices, not the frontier implementation, to enumerate both source and target endpoints. Its recorded run covers 961 string pairs, 22,815 legal anchors, 91,260 anchor/budget profiles, 317,080 profile entries, 14,384 frontier states, and 3,844 complete heuristic profiles. It includes empty strings, empty anchors, unequal lengths, budgets zero through three, 13 sharp families and five longer asymmetric boundary cases. All comparisons pass.

All five numbered paper statements have complete source proof bodies, with 20 registered targets. Their definitions use literal edit scripts over actual finite strings; extension maxima are proved attained, not assumed correct. The Challenge imports only Mathlib and contains the same definitions and statement headers. Its 20 deliberate `sorry` placeholders are absent from the proof library and Solution. The Solution imports the proof library and does not import the Challenge. `sync_challenge.py --check` checks exact source agreement, not Lean elaboration.

The classical diagonal frontier engine, suffix-array construction and Python-to-Lean refinement are **outside the formal proof scope**. `frontier_state_count` proves the arithmetic number of possible states; it is not a proof of the frontier recurrence. These components are credited to prior work and checked independently. Lean 4 and Mathlib are pinned to `v4.37.0-rc1` using the committed manifest. To perform the not-yet-run mechanical verification:

```bash
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/IndelACS/comparator.json
```

The last command requires Lean Comparator and its sandbox prerequisites to be installed. Its configuration enables NanoDa and permits only `propext`, `Quot.sound` and `Classical.choice`. This is an intended policy, not a reported kernel axiom audit. Resolve any elaboration issues before describing the development as kernel verified.

## Prior work and remaining question

The original question is in [Chockalingam et al. (2020)](https://doi.org/10.1186/s12859-020-03738-5). [Thankachan et al. (RECOMB 2018)](https://doi.org/10.1007/978-3-319-89929-9_14) already give exact bounded-edit ACS, and the furthest-reaching diagonal method is classical Landau--Vishkin. This package claims a tight bidirectional interval representation for the selected-anchor heuristic, not either older algorithm. Global anchored-edit chaining uses a different cost model, as detailed in the source audit.

The indel/varying-length computational adaptation is supplied. Whether these scores improve gene-tree reconstruction remains open. This package reports no multiplicative approximation guarantee, no new exact global edit-ACS algorithm, and no Palomar submission or acceptance.
