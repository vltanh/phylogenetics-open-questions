# Verification record

The ColorBuild job passed on revision
`84e8d3847ab3860916a61c7c4a77b6634c478ef2`:
[GitHub Actions run 46270087037, job 141368814448](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46270087037/job/141368814448).
Lean and Mathlib are pinned to `v4.37.0-rc1`.

| Check | Result |
| --- | --- |
| `lake build` | Passed: library, Challenge, and Solution |
| `lake env lean -j1 scripts/Audit.lean` | Passed: all 158 project declarations, including generated auxiliaries and Solution |
| `python3 scripts/sync_challenge_defs.py --check` | Passed: independent Challenge definitions match the library |
| `python3 checks/verify.py` (from the question directory) | Passed: all six finite instances, all minimum-color choices, hierarchy validity, and triplet display |
| `lake comparator --config <temporary CI configuration>` | Passed: recorded statement comparison and proof replay by Lean, NanoDa, and con-ron |

The audit imports every project module with `import all`, excludes the
intentional Challenge placeholders, and rejects any dependency on an axiom
outside `propext`, `Classical.choice`, and `Quot.sound`. The proof library and
Solution contain no proof placeholders or additional axioms.

The CI Comparator configuration derives from
`lean/palomar/ColorBuild/comparator.json` and supplies the installed NanoDa and
con-ron executable paths through `external_kernels`. The workflow records the
exact invocation in its “Compare the recorded statements and replay the
proofs” step.

The Python checks independently reconstruct the triplet sets and algorithm;
they supplement the universal Lean proofs. The recursive amplification in
the README remains unverified and is outside the paper and Palomar statements.
