# Verification receipt

Question: `janson2004.3` — common boundary supports in tree broadcasting.

- Verified source commit: `db9bc739e73e9a2f0654645b1a6c4de1831a0132`.
- [GitHub Actions run 46272074765](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46272074765).
- [Successful job 141374998867](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46272074765/job/141374998867).
- Date: 29 November 2026.
- Lean and Mathlib: `v4.37.0-rc1`.

The complete proof library and Palomar modules built successfully. All eight
Challenge/Solution statement comparisons passed with no definition exemptions.
NanoDa and Lean's default kernel independently accepted the Solution. The 31
axiom reports below contain only `propext`, `Classical.choice`, and `Quot.sound`.
There is no `sorryAx` or custom axiom in their dependencies. The eight intentional
Challenge placeholders are not imported by the Solution or audit.

The proof and build files below were compared with the GitHub file blobs at the
verified commit; all twelve matched exactly. Later documentation and catalogue
updates do not change these verified files.

## Proof and build source SHA-256

Paths are relative to this `lean/` directory.

```text
c041f127a37e895c88ade83a8b4c8825d5bfee0055cd387155057123c0d7bde5  CommonSupport/Branching.lean
dd33188aef04de4a378816d3ba0a352c7e7f3b8f22745927f5acb356efedebec  CommonSupport/Defs.lean
b61a06f383c7f38a11be917e1384b7bc3bc88a3c98052cac2307f7800c4c2a3c  CommonSupport/Finite.lean
cd3b36c2a5ae036e0557962ff8d187c39695d6f87d1ba2d49d54632f706cb26f  CommonSupport/Main.lean
a679649ec5d2d410e3ed122beca2db21e867ee4c7aff3d3a3a86221fd35ef792  CommonSupport/Support.lean
3dcce6186df626f5cacac1772ad42f6297f7d92b7048413141554a41992c4502  lake-manifest.json
e9bf7359b95644b9aa0666c98b0c94d2f0da6f85704dec2cf778a06347c50026  lakefile.toml
f11739c25d1640e2b3fda8a98af6d64e97d7b2b1c99840535587a9079b3afee7  lean-toolchain
cd66c2f3e9357b70bb4a2f399d382a711dd28101a73b5a1363d3d6cb85fe1eb8  palomar/CommonSupport/Challenge.lean
d9ebbde98a4c5d99e5cc2ae8d00369140a70e2a39ab785b3be9d6e62cc84318e  palomar/CommonSupport/Solution.lean
6257ab150a8da255c2f8fe7d84e0ae82aa01c827f438d086946d57cb754ca39e  palomar/CommonSupport/comparator.json
26ee30eaa1c462b5a8e9c02657bf701f5dfefd78773dcf4b8d329c4985b803d7  scripts/Audit.lean
```

## Complete axiom audit

Command: `lake env lean scripts/Audit.lean`. The following is its complete
31-declaration output, with CI timestamp prefixes removed.

```text
'CommonSupport.probability_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.witness_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.witness_succ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.mem_exclusions_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.common_iff_no_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.step_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.step_initial_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.exclusions_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.exists_stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.stationary_at_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.stationary_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.bound_subset_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.eventual_common_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.postfixed_subset_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.no_eventual_common_iff_blocking' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.heightBound_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.supports_replicate_iff' depends on axioms: [propext, Quot.sound]
'CommonSupport.common_of_surjection' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.supports_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.common_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.common_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.finite_channel_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupport.matrix_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupportChallenge.support_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupportChallenge.exact_recursion' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupportChallenge.stationarity' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupportChallenge.height_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupportChallenge.finite_channel_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupportChallenge.matrix_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupportChallenge.one_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonSupportChallenge.branch_replication' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Palomar comparison and independent kernels

Command: `lake env lake comparator --config=palomar/CommonSupport/comparator.json`.
The comparator configuration lists all eight submission theorems, has an empty
`definition_names` list, permits only the three standard axioms above, and enables
NanoDa. The successful log ends:

```text
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

## Independent exact checks

Command from the question directory: `python3 checks/verify.py`.

```text
Checked 1059 channels/degrees against direct boundary supports through depth 3.
Proper-colouring checks: common support at depth 2 iff q >= degree + 2 (q <= 6).
```

These finite computations are independent checks, not proof assumptions. The
executable Python algorithm is not extracted from Lean. Kernel acceptance checks
the formal statements; it does not establish novelty or specialist endorsement.

