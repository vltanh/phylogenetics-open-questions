# When Fitch root-support counts stabilize

[Draft paper](paper.pdf) · [LaTeX](paper.tex) · [Lean theorems on leaf colorings](FitchSupport.lean)

How few tips can carry the only state that maximum parsimony allows at the root? Steel and Charleston asked for this minimum on a complete binary tree in 1995. With ten states at height twelve, five out of 4,096 tips suffice. Four never suffice. A previously stated recurrence would give six. [1995 problem](https://doi.org/10.1007/BF02460622) · [2017 preprint, Main Theorem 2](https://arxiv.org/abs/1702.01436)

| Alphabet or tree | Result |
|---|---|
| Every even alphabet of size $2p$ | The proposed recurrence $f(h)=f(h-p)+f(h-p-1)$ holds after a finite, computable transient. Checking $2p$ successive agreements proves every later equality. |
| Every even alphabet of size at least ten | At height $2p+2$ the true value is five and the central sum is six. This is inside the range asserted by the 2017 preprint. |
| Twenty and 64 states | The last failures occur at heights 45 and 158, respectively. The accompanying integer certificates establish the exact cutoffs. |
| Every odd alphabet of size $2p-1$ | At height $kp+s$, $0\le s<p$, the minimum is $\lceil2^k(1+s/p)\rceil$. The [companion project](../herbst2017.2-fitch-extremal) also proves this result. |
| Arbitrary rooted binary topologies | The worst singleton minimum grows as $\Theta_r(n^\alpha)$ with the same exponent as on complete trees. At three states an explicit 64-leaf tree needs nine copies and the complete tree needs eight. The additive gap grows without bound. |

The companion manuscript already gives the odd formula and an arbitrary-tree placement algorithm. This manuscript supplies the corrected even-alphabet theorem and the topology bounds. Its weighted bound applies to nonnegative tip weights and is sharp in its leading constant for odd alphabets. The counts describe what some placement can achieve.

## Extensions

[The extremal tip support over all binary topologies](arbitrary-tree-fitch-support/README.md) computes, for each number of leaves and alphabet size, the worst topology that this paper asks about. [The dyadic extrema](dyadic-fitch-extrema/README.md) take up its question on the leading constant at dyadic leaf numbers: for binary characters the perfect tree is the unique worst topology at 2ʲ leaves.

## Verification

| Result | Where to check it |
|---|---|
| Actual labeled colorings, Fitch calls and lower/upper witnesses | [Character.lean](FitchSupport/Character.lean), [combined tree theorems](FitchSupport.lean) |
| All-alphabet recurrence and finite stopping certificate | [Recurrence.lean](FitchSupport/Recurrence.lean) |
| Odd closed form | [Odd.lean](FitchSupport/Odd.lean) |
| Consecutive-lag averaging and unconditional eventual equality | [Mixing.lean](FitchSupport/Mixing.lean), [Even.lean](FitchSupport/Even.lean) |
| Failure for every even alphabet of size at least ten | [Transient.lean](FitchSupport/Transient.lean) |
| Kernel-checked finite rows, permanent tails and last failures | [Tables.lean](FitchSupport/Tables.lean) |
| Weighted topology bound, exponent, and growing ternary gap | Hand proofs in Section 5 of the paper and [independent literal-set comparison](shapes.py) |

Lean checks the literal singleton theorems for every height. It also checks the lower bound for every target-containing root set and constructs witnesses for prescribed sizes up to $h+1$. The paper proves the extension to larger feasible sets, the odd residue criterion, and the algebraic asymptotic constant. The companion project formalizes all feasible odd-alphabet output sizes.

## Reproduce

From this directory, with Elan, Python 3.10+ and LaTeX installed, run the following commands. Lean and mathlib are pinned to 4.19.0.

```sh
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Data.Fintype.Card Mathlib.Data.Finset.Lattice.Fold Mathlib.Algebra.Order.Floor.Div Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake build
python3 verify.py
python3 verify.py --even 20
python3 shapes.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The Python checks use the standard library. The literal-set replay checks every feasible labeled message for alphabets of size 2 through 10 and heights 0 through 16. The finite Lean rows use kernel reduction. The universal stabilization proof is independent of the rows and of the Python calculations.

The December 1, 2026 integration replay passes the original v4.19 build. [FullAudit.lean](FullAudit.lean) checks all 411 safe logical project declarations, including private and generated helpers, with only standard axioms. It separately excludes 433 unsafe compiler-generated `_cstage` runtime implementations, which Lean prevents from entering proofs; their erased proof fields are not extra trusted axioms. Original mathematical sources and pins are unchanged. [Executed evidence](checks/kernel-verification.json).
