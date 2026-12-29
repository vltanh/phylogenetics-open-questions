import Mathlib

/-! Definitions shared literally with the independent Palomar Challenge. -/

namespace NonbinaryME

open scoped BigOperators

abbrev Leaf := Fin 4
abbrev Pair := Fin 6
abbrev Split := Fin 3

noncomputable def leftEnd : Pair → Leaf := ![0, 0, 0, 1, 1, 2]
noncomputable def rightEnd : Pair → Leaf := ![1, 2, 3, 2, 3, 3]
noncomputable def pairClass : Pair → Split := ![0, 1, 2, 2, 1, 0]

noncomputable def predict {P E : Type*} [Fintype E] (M : P → E → ℝ) (x : E → ℝ) (p : P) : ℝ :=
  ∑ e, M p e * x e

noncomputable def loss {P E : Type*} [Fintype P] [Fintype E]
    (w d : P → ℝ) (M : P → E → ℝ) (x : E → ℝ) : ℝ :=
  ∑ p, w p * (d p - predict M x p) ^ 2

noncomputable def Normal {P E : Type*} [Fintype P] [Fintype E]
    (w d : P → ℝ) (M : P → E → ℝ) (x : E → ℝ) : Prop :=
  ∀ e, ∑ p, w p * (d p - predict M x p) * M p e = 0

noncomputable def Minimizes {P E : Type*} [Fintype P] [Fintype E]
    (w d : P → ℝ) (M : P → E → ℝ) (x : E → ℝ) : Prop :=
  ∀ y, loss w d M x ≤ loss w d M y

noncomputable def starMatrix (p : Pair) (i : Leaf) : ℝ :=
  if leftEnd p = i ∨ rightEnd p = i then 1 else 0

noncomputable def total {E : Type*} [Fintype E] (x : E → ℝ) : ℝ := ∑ e, x e

noncomputable def oppositeVar (v : Pair → ℝ) : Split → ℝ :=
  ![v 0 + v 5, v 1 + v 4, v 2 + v 3]

noncomputable def oppositeSum (d : Pair → ℝ) : Split → ℝ :=
  ![d 0 + d 5, d 1 + d 4, d 2 + d 3]

noncomputable def starDen (v : Pair → ℝ) : ℝ :=
  oppositeVar v 0 * oppositeVar v 1 +
  oppositeVar v 0 * oppositeVar v 2 +
  oppositeVar v 1 * oppositeVar v 2

noncomputable def flux (v d : Pair → ℝ) : Split → ℝ :=
  ![(oppositeVar v 2 * (oppositeSum d 0 - oppositeSum d 1) +
       oppositeVar v 1 * (oppositeSum d 0 - oppositeSum d 2)) / starDen v,
    (oppositeVar v 2 * (oppositeSum d 1 - oppositeSum d 0) +
       oppositeVar v 0 * (oppositeSum d 1 - oppositeSum d 2)) / starDen v,
    (oppositeVar v 1 * (oppositeSum d 2 - oppositeSum d 0) +
       oppositeVar v 0 * (oppositeSum d 2 - oppositeSum d 1)) / starDen v]

noncomputable def projected (v d : Pair → ℝ) (p : Pair) : ℝ :=
  d p - v p * flux v d (pairClass p)

noncomputable def fitStar (v d : Pair → ℝ) : Leaf → ℝ :=
  let q := projected v d
  let x₀ := (q 0 + q 1 - q 3) / 2
  ![x₀, q 0 - x₀, q 1 - x₀, q 2 - x₀]

noncomputable def starScore (v d : Pair → ℝ) : ℝ :=
  (oppositeVar v 1 * oppositeVar v 2 * oppositeSum d 0 +
   oppositeVar v 0 * oppositeVar v 2 * oppositeSum d 1 +
   oppositeVar v 0 * oppositeVar v 1 * oppositeSum d 2) / starDen v

noncomputable def cutVector : Split → Pair → ℝ :=
  ![![0, 1, 1, 1, 1, 0], ![1, 0, 1, 1, 0, 1], ![1, 1, 0, 0, 1, 1]]

noncomputable def quartet (b : Leaf → ℝ) (h : ℝ) (s : Split) (p : Pair) : ℝ :=
  predict starMatrix b p + h * cutVector s p

noncomputable def starGapNumerator (v : Pair → ℝ) : Split → ℝ :=
  ![oppositeVar v 0 * (oppositeVar v 1 + oppositeVar v 2) -
       oppositeVar v 1 * oppositeVar v 2,
    oppositeVar v 1 * (oppositeVar v 0 + oppositeVar v 2) -
       oppositeVar v 0 * oppositeVar v 2,
    oppositeVar v 2 * (oppositeVar v 0 + oppositeVar v 1) -
       oppositeVar v 0 * oppositeVar v 1]

noncomputable def StarSafe (v : Pair → ℝ) : Prop := ∀ s, 0 ≤ starGapNumerator v s

noncomputable def objectVariance (w : Leaf → ℝ) (p : Pair) : ℝ :=
  (w (leftEnd p) * w (rightEnd p))⁻¹

noncomputable def familyWeights (r : ℝ) : Leaf → ℝ := ![1, r, r, r ^ 2]
noncomputable def familyDen (r : ℝ) : ℝ := r ^ 2 + 4 * r + 1
noncomputable def familyShift (r : ℝ) : Leaf → ℝ :=
  ![(-r ^ 2 + 2 * r + 1) / familyDen r,
    2 * r / familyDen r,
    2 * r / familyDen r,
    (r ^ 2 + 2 * r - 1) / familyDen r]
noncomputable def familyFit (r : ℝ) (b : Leaf → ℝ) (h : ℝ) (i : Leaf) : ℝ :=
  b i + h * familyShift r i

noncomputable def productA (w : Leaf → ℝ) : ℝ := w 0 * w 1 + w 2 * w 3
noncomputable def productB (w : Leaf → ℝ) : ℝ := w 0 * w 2 + w 1 * w 3
noncomputable def productC (w : Leaf → ℝ) : ℝ := w 0 * w 3 + w 1 * w 2

noncomputable def objectGap (w : Leaf → ℝ) : Split → ℝ :=
  ![productA w * (productB w + productC w) - productB w * productC w,
    productB w * (productA w + productC w) - productA w * productC w,
    productC w * (productA w + productB w) - productA w * productB w]

noncomputable def familyResidual (r : ℝ) : Leaf → Leaf → ℝ :=
  ![![0, 2 * r ^ 2 / familyDen r, 2 * r ^ 2 / familyDen r, -4 * r / familyDen r],
    ![2 * r ^ 2 / familyDen r, 0, -4 * r / familyDen r, 2 / familyDen r],
    ![2 * r ^ 2 / familyDen r, -4 * r / familyDen r, 0, 2 / familyDen r],
    ![-4 * r / familyDen r, 2 / familyDen r, 2 / familyDen r, 0]]

noncomputable def groupMass {X : Type*} [Fintype X] (g : X → Leaf) (w : X → ℝ) (i : Leaf) : ℝ :=
  ∑ x, if g x = i then w x else 0

noncomputable def cutCoeff {X : Type*} [DecidableEq X] (S : Finset X) (p : X × X) : ℝ :=
  if (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S) then 1 else 0

noncomputable def groupSet {X : Type*} [Fintype X] [DecidableEq X] (g : X → Leaf) (i : Leaf) : Finset X :=
  Finset.univ.filter (fun x => g x = i)

noncomputable def decoratedMatrix {X E : Type*} [Fintype X] [DecidableEq X]
    (g : X → Leaf) (S : E → Finset X) (p : X × X) : Sum Leaf E → ℝ
  | .inl i => cutCoeff (groupSet g i) p
  | .inr e => cutCoeff (S e) p

noncomputable def macroSide : Leaf → Bool := ![false, true, true, false]
noncomputable def macroCut (i j : Leaf) : ℝ := if macroSide i = macroSide j then 0 else 1

noncomputable def graftData {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E]
    (g : X → Leaf) (S : E → Finset X) (base : Sum Leaf E → ℝ)
    (h : ℝ) (p : X × X) : ℝ :=
  predict (decoratedMatrix g S) base p + h * macroCut (g p.1) (g p.2)

noncomputable def graftFit {E : Type*} (r : ℝ) (base : Sum Leaf E → ℝ) (h : ℝ) : Sum Leaf E → ℝ
  | .inl i => base (.inl i) + h * familyShift r i
  | .inr e => base (.inr e)

end NonbinaryME
