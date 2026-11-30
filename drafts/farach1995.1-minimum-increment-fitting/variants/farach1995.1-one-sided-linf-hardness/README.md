# Claimed — Farach–Kannan–Warnow minimum increment (1995)

**Question:** `farach1995.1`. Does upward-only L∞ additive-tree fitting admit a polynomial-time exact algorithm?

**Answer:** no unless P=NP. Even for genuine integer metrics with off-diagonal entries in {21,...,41}, distinguishing optimum ≤4 from optimum ≥9/2 is NP-hard. The exact decision problem is NP-complete; no approximation ratio <9/8 unless P=NP. Prior two-sided hardness of Agarwala et al. (1999) is credited; the one-sided interval table and distinct-label four-point soundness are separate.

- [Draft paper](docs/paper.md) (complete argument).
- [Lean definitions](lean/IncrementHardness/Defs.lean) and [proof draft](lean/IncrementHardness/Main.lean).
- [Palomar challenge](lean/palomar/IncrementHardness/Challenge.lean), [solution](lean/palomar/IncrementHardness/Solution.lean), [Comparator configuration](lean/palomar/IncrementHardness/comparator.json), [metadata](lean/palomar/IncrementHardness/formalization.yaml).
- [Exact construction checks](checks/verify.py): 42,624 layouts and 5,322,240 pair bounds passed locally.

The mathematical proof is complete for the original objective. The Lean source has been manually drafted against the paper; compilation was not requested and has not been run. Do not call it kernel-verified. The formal result is the gap at the level of symmetric matrices satisfying distinct-label four-point inequalities, and the explicit star witness. NP membership, the 3SAT source theorem and complexity transfer are in the paper. The Palomar package needs a build and Comparator replay before actual submission. No claim of priority over literature not found.

## Reproduction

```sh
python3 checks/verify.py
cd lean
lake update
lake build IncrementHardness Palomar
lake env lean scripts/Audit.lean
```

See [statement map](docs/statement-map.md). The directory follows the reference package layout; source paper is Markdown rather than a compiled PDF. No changes outside this question directory.
