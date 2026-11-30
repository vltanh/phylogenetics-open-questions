# Verification record

## Mathematical and source review

The original four-gamete problem model, exact column reduction, compatible-row bound, oriented-support injection, laminarity, `2h−3` split bound, optimum-one exception, generic approximation guarantee, cubic decision kernel, and phase-equation backend were independently reviewed by collaborating agents. The formal arguments use actual finite Boolean matrices and mixture functions. No numerical bound or main characterization is supplied as a hypothesis.

The main guarantee permits projected comparison solutions to merge. If projection leaves at most one haplotype, reduced coordinates must be empty; the Lean proof handles this branch explicitly.

## Executable checks

`python checks/verify.py` passed:

- 3,440 exhaustive nonempty genotype matrices with at most three columns and three distinct rows, compared with all compatible haplotype subsets: 2,010 feasible and 1,430 infeasible.
- Exact optimum preservation under compression and the bound for every feasible reduced output on those inputs.
- 20,640 exact decision-kernel budget checks, including budgets zero and one.
- 2,086 nonempty compatible row families through four columns and 906 laminar families on nonempty ground sets of size at most four.
- 100 seeded expansion/complement/constant-column cases.
- Sharpness parameters `r=2,…,50`; at `r=50`, the optimum is 51 and another feasible output has 100 haplotypes.

These are independent finite checks, not a general proof or a Lean kernel check. `checks/verification-results.json` records the exact implementation hash and output.

## Lean and Palomar

The ten paper targets have identical written signatures in the independent challenge, solution wrappers and source modules. Definition modules import no solved target. Proof modules and solution wrappers contain no proof holes or extra axioms; the ten challenge placeholders are intentional Palomar stubs. The package audit validates official v0.4 metadata, compares signature text, scans proof source, and checks archive/manifest hashes.

The Lean scripts have **not** been compiled. The Palomar comparator and Nanoda have **not** been run. API/source review does not establish that every elaboration step succeeds. The status is **Claimed**.

The formal boundary excludes the executable program, complexity analysis, external linear-time oracle and hardness reduction, direct `k≤1` observation, and parameterized sharpness family. Every numbered finite paper statement is represented by a target. The reduction algorithm itself supplies a directly checkable coordinate certificate; its three structural fields are checked by the executable.

## Paper rendering

The coordinating agent builds and renders `docs/paper.pdf` before final packaging. The final archive requires that PDF; the interim `--allow-missing-pdf` flag exists only for a draft checkpoint.
