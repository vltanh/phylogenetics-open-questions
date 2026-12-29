# Accuracy and safety radii for Fitch ancestral-state reconstruction

[Read the manuscript](paper.pdf) · [LaTeX source](paper.tex)

The project studies the root of a known binary tree. It resolves the deterministic safety-radius question and the model-based fair-coin conjecture posed by Herbst, Li and Steel. Both classifications cover trees with arbitrarily many leaves. The manuscript includes an introduction, a literature review, proofs, and a discussion of the remaining clock problem. [Original paper](https://doi.org/10.1007/s00285-019-01330-x)

## How much substitution can ordinary Fitch tolerate?

Weight a changed edge at depth *d* by *q* to the power *d*, counting a root edge at depth one. Let *C* be the sum over all changed edges. The critical discount is **(√5 − 1)/2 ≈ 0.618034**. At and above this discount, up to *q* = 1, the following budgets are optimal.

| Budget | What the root set guarantees |
|---|---|
| C < q | The true root state is its only member |
| C < q + q² | The true root state is a member |

Both inequalities are sharp at equality already on two-state trees. Below the critical discount, the truth can be excluded with arbitrarily small budget. These are deterministic statements about an evolutionary history and require no substitution model.

With arbitrary nonnegative edge costs, two numbers per vertex suffice to compute the exact minimum costs of losing uniqueness and excluding the truth. Two labels suffice to attain the minima on **every** topology. [Lean proof of the sharp threshold](Safety.lean) · [Lean proof of the weighted algorithm](Weighted.lean) · [Python implementation](safety_radius.py)

Given only upper bounds on the marginal change probability of each edge, a linear-size LP computes the **largest possible probability of failure**, even with arbitrary dependence between substitutions. A distribution on two-state histories attains this worst case. The paper proves the duality result. The optional numerical implementation uses SciPy. [Marginal-risk implementation](marginal_risk.py)

## When does parsimony beat a fair coin?

In the symmetric Neyman model, the fair-coin estimator walks from the root to a leaf, choosing each child with probability one half, then reports its state. Under a molecular clock every single leaf has the same accuracy as this estimator.

| States | Ordinary Fitch on arbitrary trees | Ordinary Fitch under a clock |
|---|---|---|
| 2–5 | At least as accurate as the coin on every tree | At least as accurate as each leaf |
| 6–8 | Every shape with at least three leaves admits strict reversal | Dominance through eight leaves for all branch lengths. Larger trees remain open. |
| 9 or more | Every shape with at least three leaves admits strict reversal | Every such shape admits strict reversal |

Dominance for two through five states is strict with at least three leaves and positive finite lengths. The paper also gives the full range of three-leaf accuracy gaps, an all-alphabet lower bound, and an explicit low-substitution-rate regime where ordinary Fitch has a strict advantage even for state-dependent transition rules. Jin's earlier twenty-state clock example is credited and reproduced. [Earlier counterexample](https://clopen.solutions/submissions/aim-paper-main-43/v1/)

## A constructive alternative for every alphabet

The two-candidate estimator passes at most two labels per fork and needs no branch lengths. It preserves intersections. On a conflict it takes a uniform representative from each side, with a three-state full-alphabet exception. It meets the coin's accuracy on every tree for every alphabet. It wins strictly on every tree with at least three leaves and positive finite branch lengths. [All-alphabet Lean theorem](Positive.lean) · [Estimator](two_candidate.py)

```python
from random import Random
from two_candidate import reconstruct
from safety_radius import safety_radii

reconstruct(((1, 1), (1, 2)), alphabet_size=20, rng=Random(7))  # 1
# Direct edge costs 5, cherry stem 2, and the two cherry edges cost 1 each.
safety_radii(((5, None), (2, ((1, None), (1, None)))))  # (2, 6)
```

## Reproduce

From this directory, with Elan and Python 3.10+ installed, run the following commands. Lean and Mathlib are pinned to 4.19.0.

```sh
lake exe cache get Mathlib.Data.Real.Basic Mathlib.Data.Real.Sqrt Mathlib.Data.ENNReal.Basic Mathlib.Algebra.Order.Archimedean.Basic Mathlib.Data.Fintype.Prod Mathlib.Data.Nat.Choose.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity Mathlib.Tactic.IntervalCases
lake build
python3 verify_fitch.py
python3 verify_positive.py
```

The witness and positive-result checks use the Python standard library. The latter compares the safety algorithm with exhaustive vertex colorings and independently verifies the two-candidate transition formulas from labeled messages. With SciPy installed, `python3 verify_positive.py --lp` additionally compares the compact LP with the full primal over failing histories. With NumPy installed, the following rebuilds 1,074 exact continuous-domain certificates for six, seven and eight states on clock trees through eight leaves.

```sh
python3 clock_certificates.py --max-leaves 8
```

Compile the manuscript twice with pdfLaTeX (including TikZ).

## Formal coverage

| Claim | Lean theorem or verification |
|---|---|
| Ordinary Fitch, two through five states, arbitrary real parameters and trees | [Literal.lean](Literal.lean), `Fitch.Literal.literal_all_trees` |
| Tripod identities, sign thresholds, sharp lower endpoints | [Fitch.lean](Fitch.lean), including `tripod_identity`, `nonclock_minimum`, `clock_sharp_lower` |
| Deterministic optimal discount and both sharp budgets on literal Fitch sets | [Safety.lean](Safety.lean), `sharp_threshold`, `unique_of_budget_lt`, `exclusion_cost`, `radii_attained` |
| Arbitrary edge costs, arbitrary alphabet lower bound and exact binary witnesses | [Weighted.lean](Weighted.lean), `lower` and `exact_radii` |
| Two-candidate rule for every alphabet and tree | [Positive.lean](Positive.lean), `two_candidate_all_alphabets` on the reduced set laws |

The manuscript derives the all-alphabet tripod and two-candidate formulas from labeled observations. It gives hand proofs for strictness, all-shapes sign reversal, the sharp local coefficient, the upper tripod endpoints, the marginal-risk LP duality, the rare-substitution expansion, and decision-theoretic dominance. The bounded clock result uses the exact Python certificates. The labeled small-alphabet bridge and direct six-state replay in `Literal.lean` use `native_decide`, adding `Lean.ofReduceBool` to their trust base. The deterministic safety theorems and the two-candidate comparison use ordinary kernel-checked proofs. This is a working manuscript.
