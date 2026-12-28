# Exact composition-conditioned maximum-match distributions

**Question:** `needleman1970.1`, Needleman & Wunsch (1970), §3, p. 446.

**Mathematical status: Claimed.** Both one-sided and two-sided composition-preserving nulls are covered, with exact integer counts of distinct words and exact rational significance values. For nonnegative integer cell scores and free gaps, a fixed sequence of length m requires at most (M+1)^m distinct frontiers; directional affine gaps need at most (mM+1)^(2m+1). Multiply by the number of possible remaining-composition vectors. Arbitrary exact rational directional gap costs are covered by an archive DP, without the compact bound. This is a parameterized algorithm, not a claim of efficient balanced long-protein computation. The exact recurrence solves the requested probabilities; novelty and independent specialist review remain open.

## Files
- [Paper source](docs/paper.tex): full proof, original necessary paths, complexity and literature.
- [Proof library](lean/CompositionFrontier/Main.lean): five kernel-checked theorems matching the paper’s counting theorem and local frontier lemmas.
- [Palomar Challenge](lean/palomar/CompositionFrontier/Challenge.lean), [Solution](lean/palomar/CompositionFrontier/Solution.lean), [comparator](lean/palomar/CompositionFrontier/comparator.json), [registry metadata](lean/palomar/CompositionFrontier/formalization.yaml).
- [Exact reference implementation/checks](checks/verify.py).
- [Selection and literature](SELECTION.md).

## Reproduce

```sh
python3 checks/verify.py
cd docs && latexmk -pdf paper.tex && cd ..
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The Lean v4.37.0-rc1 build and local axiom audits passed for all five targets. The Palomar metadata validates against schema v0.4. Challenge contains five intentional theorem holes. The manuscript and exact Python checks cover the necessary-path interpretation and complexity results outside the five Lean targets. Comparator, NanoDa and registry submission remain pending. The TeX source renders as a four-page PDF.

## Exact example
`free_hist("ABA", {"A":2,"B":1}, lambda a,b: int(a==b))` returns counts {2:2,3:1}; the upper tail at 3 is 1/3. To compute the joint null use `both_hist` or `both_archive_hist`. The source requires exact integers or Fraction values, not approximate floating-point scores.
