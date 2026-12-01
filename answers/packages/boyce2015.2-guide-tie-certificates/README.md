# Partial — boyce2015.2: exact UPGMA guide-tie certificates

For **any finite symmetric rational distance matrix**, run exact UPGMA once. Its unranked binary guide is unique among all legal tie resolutions **if and only if every selected pair is strictly closer than every other pair incident to either selected cluster**. Harmless equal minima on disjoint pairs are allowed. Failure yields two complete legal traces with incompatible clades.

A second result gives two distinct length-five sequence triples with the same unigram matrix but stable versus unstable final alignments under a fixed uniform scoring procedure, with every profile optimum unique. Thus the matrix alone cannot decide final-alignment stability even in that restricted setting.

This settles the UPGMA guide component of Boyce–Sievers–Higgins (2015), catalogue question `boyce2015.2`. The overall status is **Partial** because final-MSA equality, other guide methods and implementation-specific input-order behavior remain outside the general theorem.

The proof credits the classical disjoint-swap machinery of Gronau–Moran. Prior multidendrogram and ties-in-proximity work is explicitly discussed; historical priority for the precise diagnostic is unverified. `RESEARCH.md` records repository and literature exclusions. The [full alignment-quality selection audit](SELECTION.md) records all 45 theoretical entries and the research priorities.

## Contents

- `docs/paper.tex` / `docs/paper.pdf`: manuscript with complete proofs.
- `docs/theorem-map.md`: every numbered paper statement mapped to literal Lean targets.
- `lean/GuideTies/`: source-reviewed Lean development on actual finite partitions and original-data averages.
- `lean/palomar/GuideTies/`: independent Challenge/Solution, comparator configuration and formalization metadata.
- `checks/detect.py`: exact heap-based detector and two-guide witness generator.
- `checks/verify.py`: independent original-data replay and exhaustive all-hierarchy oracle.
- `checks/profile_witness.py`: all-path profile examples separating guide ambiguity from final-MSA ambiguity.
- `SUBMISSION.md`: Palomar handoff and prepared verification commands.

## Reproduce

```bash
python checks/detect.py checks/example.json
python checks/verify.py
python checks/profile_witness.py
python lean/scripts/sync_palomar.py --check
```

The example is a strict four-point metric whose six raw distances are distinct. Averaging creates an overlapping minimum at the second merge, producing incompatible clades `{0,1,2}` and `{0,1,3}`.

The detector accepts nonempty symmetric nonnegative matrices with zero diagonal and starts from singleton blocks. The mathematical theorem also allows signed rational entries and arbitrary valid finite block states. The detector uses exact integers or rational strings as input. It rejects floating-point values; it does not silently introduce a tie tolerance. Its implementation uses `O(n² log n)` arithmetic operations and `O(n²)` storage, with arithmetic bit costs accounted for separately in the paper.

## Verification status

Passed: 1,784 exhaustive small matrices, 120 additional rational matrices, 3 larger certificate replays and 4 named regressions. The profile examples examine 22,166 complete paths across twelve unique-optimum merges. Internal agents reviewed the mathematical proof and Lean source.

**Lean was not compiled or kernel-checked.** Axiom inspection, Comparator, NanoDa and external Palomar submission have not run. No human expert review, submission, acceptance or exhaustive novelty certification is claimed. These are complete source proofs prepared for submission validation.
