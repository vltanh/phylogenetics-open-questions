# When does Fitch parsimony beat a coin toss?

[Read the seven-page manuscript](paper.pdf). The question is about estimating the ancestral state at the root of a known tree. The coin estimator walks from the root to a leaf, choosing between children with equal probability at each fork. Fitch uses all leaf states and breaks ties uniformly at the root. Edge lengths are arbitrary and the evolutionary model is the symmetric Neyman model on r states.

| Alphabet | Arbitrary rooted binary trees | Trees under a molecular clock |
|---|---|---|
| 2–5 | Fitch is at least as accurate on every tree | Holds on every tree |
| 6–8 | Every shape with at least three leaves admits strict reversal | Holds through eight leaves for all clock lengths. Larger trees remain open here. |
| 9 or more | Every shape with at least three leaves admits strict reversal | Every such shape admits strict reversal even under the clock |

On every tree with at least three leaves and positive finite lengths, the positive comparison is strict for two through five states. The paper also derives a quantitative lower bound for every alphabet, identifies the complete range of three-leaf accuracy gaps with and without a clock, and gives exact branch parameters realizing the worst clock deficit. For six states the simplest nonclock example has Fitch accuracy 269/540 and coin accuracy 270/540.

Herbst, Li and Steel posed the coin comparison in 2019 and proved the two-state case. Li, Steel and Zhang posed the single-leaf clock question in 2008. Jin posted a three-leaf, twenty-state clock counterexample in October 2026. The exact checker reproduces that example. [2019 conjecture](https://doi.org/10.1007/s00285-019-01330-x) · [2008 clock question](https://doi.org/10.1080/10635150802203898) · [Jin's earlier counterexample](https://clopen.solutions/submissions/aim-paper-main-43/v1/)

## Reproduce the proofs

From this folder, with Elan and Python 3.10+ installed, run:

```sh
lake exe cache get Mathlib.Data.Real.Basic Mathlib.Data.Fintype.Prod Mathlib.Data.Nat.Choose.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity Mathlib.Tactic.IntervalCases
lake build
python3 verify_fitch.py
```

The Lean toolchain and Mathlib are pinned to 4.19.0. The Python witness checker uses only the standard library. The clock certificates additionally require NumPy. With NumPy installed, run:

```sh
python3 clock_certificates.py --max-leaves 8
```

This rebuilds 1,074 certificates over 358 ranked shapes for each of three alphabet sizes. Each certificate covers the full continuous branch-length domain. The script uses exact integers, checks its three-leaf polynomial against an independent formula, and stops on the first negative coefficient. To rebuild the manuscript, compile [paper.tex](paper.tex) twice with pdfLaTeX.

## Formal coverage

| Theorem or calculation | Where to inspect it |
|---|---|
| Every finite tree, real edge retentions, 2–5 states | `Fitch.Literal.literal_all_trees` in [Literal.lean](Literal.lean) |
| Finite set-law reduction and tree induction | `Fitch.small_tables` and `Fitch.all_trees` in [Fitch.lean](Fitch.lean) |
| Exact formula with four independent branch parameters, strict examples for every r ≥ 6, clock examples for every r ≥ 9 | `Fitch.tripod_identity`, `Fitch.negative_all_large`, `Fitch.clock_negative_all_large` |
| Sharp lower endpoints of the three-leaf ranges | `Fitch.nonclock_minimum`, `Fitch.clock_sharp_lower`, `Fitch.clock_minimum_attained` |
| Six-state counterexample evaluated with labeled sets on the actual tree | `Fitch.Literal.six_state_direct` |
| All-shapes sign reversal, strictness, sharp local constant and upper endpoints | Sections 5–6 of the manuscript, by hand |
| Clock trees through eight leaves for 6–8 states | Section 7 and [clock_certificates.py](clock_certificates.py), an exact Python certificate |

The all-alphabet tripod theorems use the four-event probability calculation in the manuscript. Their equivalence to the labeled evolutionary process for arbitrary alphabet size is proved there. For the small-alphabet induction, Lean also checks the passage from the reduced state space to literal labeled sets. The reduced proof uses kernel reduction. The labeled-set bridge and the direct six-state replay use Lean's `native_decide` for finite exact calculations, which adds `Lean.ofReduceBool` to their trust base.

The manuscript has not undergone independent peer review.
