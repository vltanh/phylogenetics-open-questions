# Claimed — Farach–Kannan–Warnow minimum increment (1995)

**Question:** `farach1995.1`. Does upward-only L∞ additive-tree fitting admit a polynomial-time exact algorithm?

**Answer:** no unless P=NP. Even for genuine integer metrics with off-diagonal entries in {21,...,41}, distinguishing optimum ≤4 from optimum ≥9/2 is NP-hard. The exact decision problem is NP-complete. An approximation ratio below 9/8 implies P=NP. The proof adapts Agarwala et al.’s two-sided gadgets. This variant strengthens the reductions in #500 and #519 with a four-point argument that also works on metric inputs. The main package records the published complexity answer and proves centering identities. [Main package](../../README.md).

- [Draft paper](docs/paper.md) (complete argument).
- [Lean definitions](lean/IncrementHardness/Defs.lean) and [proofs](lean/IncrementHardness/Main.lean).
- [Palomar challenge](lean/palomar/IncrementHardness/Challenge.lean), [solution](lean/palomar/IncrementHardness/Solution.lean), [Comparator configuration](lean/palomar/IncrementHardness/comparator.json), [metadata](lean/palomar/IncrementHardness/formalization.yaml).
- [Exact construction checks](checks/verify.py): 42,624 layouts and 5,322,240 pair bounds passed locally.

The pinned Lean build and local axiom audits passed for the gap theorem and its supporting proofs. Lean checks the explicit star witness and the gap for symmetric matrices satisfying distinct-label four-point inequalities. The manuscript provides the tree interpretation, source 3-SAT theorem and complexity argument. Comparator and NanoDa validation remain pending.

## Reproduction

```sh
python3 checks/verify.py
cd lean
lake exe cache get
lake build IncrementHardness Palomar
lake env lean scripts/Audit.lean
```

The manuscript is distributed as Markdown. [Statement map](docs/statement-map.md).
