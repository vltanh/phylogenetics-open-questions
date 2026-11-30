# Exact four-sequence obstructions to bipartition refinement

**Result status: Partial.** See [STATUS.md](STATUS.md) for the established result, unresolved part of the original question, and decision to move on.

**Question:** `berger1991.1` (Berger–Munson, 1991). **Status:** partial mathematical answer for an explicitly stated refinement model; manually reviewed, uncompiled Lean proof draft.

A split-and-realign iteration can remain trapped even when it considers **all seven bipartitions**, performs exact profile realignment, and allows arbitrary tied updates. For four distinct singleton strings, the two alignments `ab|cd` and `cd|ab` form a closed basin precisely when twelve explicit inequalities hold. The paper classifies this entire six-dimensional scoring cone, rather than checking one random schedule.

## Results

- There are 75 literal alignments and 27 one-step successors of `ab|cd`, realizing 13 of the 15 unordered column partitions. The excluded partitions are the other two perfect matchings.
- With pair rewards `(ab,ac,ad,bc,bd,cd) = (2,3,-5,-5,3,2)`, every nondecreasing refinement remains at score 4, while the global optimum is 6.
- Every first exit loses at least 1. The path `ab|cd → b|ac|d → ac|bd`, with rewards `4 → 3 → 6`, attains that escape bound.
- Within the characterized class, the infimum local/global **reward** ratio is exactly 1/2. Every ratio strictly between 1/2 and 1 occurs.
- Every independent perturbation of the six rewards by less than 1/3 preserves the trap and superior target. Radius 1/3 is sharp for the strict-basin property.
- For any constant gap cost `g ≥ 0`, replacing each substitution reward `w` with `w−2g` subtracts exactly `12g` from every alignment score. All comparisons, ties and escape differences remain valid. Ratios refer only to the unshifted reward.

See [the paper](docs/paper.pdf), [source](docs/paper.tex), and [the independent Challenge](lean/palomar/RefinementTrap/Challenge.lean).

## Exact scope and prior work

The operation preserves the literal order and columns of each induced profile. `Move` quantifies every nonempty proper row subset. `Packed` and `profile` construct all alignments directly; no hand-selected neighborhood is assumed by the proof.

The example concerns four distinct one-letter sequences with a configurable symmetric substitution score and zero gap costs, plus the exact transfer to proportional constant gap costs above. It addresses a clearly specified subcase of the author's optimization question. It does **not** establish failure for the original MUSEQAL defaults, arbitrary protein matrices, affine gap accounting, or the original initialization. Biological accuracy is not tested.

The general limitation of hill climbing was already known. The contribution proposed for review is the complete four-singleton neighborhood/score characterization and its sharp robustness and quantitative consequences. Publication priority requires specialist review. [RESEARCH.md](RESEARCH.md) records the source access limitation, freshness check and unfinished directions.

## Verification status

The mathematics was checked against independent literal-profile enumerations. The Lean sources mirror every numbered paper statement and use no added axioms, admitted proofs or native-computation oracle in the library or Solution. The independent Challenge intentionally leaves its theorem proofs open.

**Lean was not compiled.** These are proof scripts reviewed at source level, not kernel-verified theorems. Comparator, NanoDa, actual axiom dependency checks and external Palomar submission were not run. The supplied package is prepared for those checks and submission review; no acceptance is claimed.

| Check | Result |
| --- | --- |
| Literal aligned-column states | 75 alignments, 27 neighbors, 13 neighbor patterns |
| Scoring-cone exhaustive audit | All 15,625 vectors in `{-2,-1,0,1,2}^6` |
| Parametric sharpness audit | 28 exact rational parameter choices |
| Six-dimensional robustness | 64 vertices of the radius-1/4 box; exact radius-1/3 boundary |
| Constant-gap identity | 300 exact alignment/penalty cases |
| Independent integration implementation | Permutations and bitmask columns; same counts and cone, 15,625 score vectors |
| Paper/Lean interface | 26 identical Challenge/Solution theorem signatures and identical definition bodies |

## Reproduce

```sh
python3 checks/verify.py
python3 checks/integration_check.py
python3 lean/scripts/sync_interfaces.py --check
python3 checks/solve.py --weights 2 3 -5 -5 3 2 --gap 1
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The diagnostic accepts six rational weights and reports the exact global optimum, all best neighbors, all twelve cone margins, and the best exit score. It is a small exact diagnostic for this characterized class, not a general-purpose biological aligner.

Optional downstream kernel checks, not run here:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RefinementTrap/comparator.json
```

## Palomar package

[PALOMAR.md](PALOMAR.md) gives project coordinates and the remaining validation steps. [The v0.4 metadata](lean/palomar/RefinementTrap/formalization.yaml) maps all statements and reports draft status. Run `python3 checks/package.py` to reproduce `submission.zip`, its member manifest and SHA-256 checksum.

The directory follows `fischer2025-perfect.3-fixing-taxon-extremum`: `docs/`, `lean/`, independent `lean/palomar/`, `checks/`, and an audit script. Lean 4.37.0-rc1 and the exact Mathlib dependency revision are pinned.

## Credits and license

The-Anh Vu-Le directed the task. OpenAI Codex developed this construction, manuscript and source proof drafts. Another agent independently checked the finite mathematics. No human line-by-line review is claimed. Apache-2.0; see [LICENSE](LICENSE).
