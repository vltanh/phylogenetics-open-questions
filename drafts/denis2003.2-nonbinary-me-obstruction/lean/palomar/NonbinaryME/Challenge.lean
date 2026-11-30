import Mathlib

/-! Definitions shared literally with the independent Palomar Challenge. -/

namespace NonbinaryME

open scoped BigOperators

abbrev Leaf := Fin 4
abbrev Pair := Fin 6
abbrev Split := Fin 3

def leftEnd : Pair → Leaf := ![0, 0, 0, 1, 1, 2]
def rightEnd : Pair → Leaf := ![1, 2, 3, 2, 3, 3]
def pairClass : Pair → Split := ![0, 1, 2, 2, 1, 0]

def predict {P E : Type*} [Fintype E] (M : P → E → ℝ) (x : E → ℝ) (p : P) : ℝ :=
  ∑ e, M p e * x e

def loss {P E : Type*} [Fintype P] [Fintype E]
    (w d : P → ℝ) (M : P → E → ℝ) (x : E → ℝ) : ℝ :=
  ∑ p, w p * (d p - predict M x p) ^ 2

def Normal {P E : Type*} [Fintype P] [Fintype E]
    (w d : P → ℝ) (M : P → E → ℝ) (x : E → ℝ) : Prop :=
  ∀ e, ∑ p, w p * (d p - predict M x p) * M p e = 0

def Minimizes {P E : Type*} [Fintype P] [Fintype E]
    (w d : P → ℝ) (M : P → E → ℝ) (x : E → ℝ) : Prop :=
  ∀ y, loss w d M x ≤ loss w d M y

def starMatrix (p : Pair) (i : Leaf) : ℝ :=
  if leftEnd p = i ∨ rightEnd p = i then 1 else 0

def total {E : Type*} [Fintype E] (x : E → ℝ) : ℝ := ∑ e, x e

def oppositeVar (v : Pair → ℝ) : Split → ℝ :=
  ![v 0 + v 5, v 1 + v 4, v 2 + v 3]

def oppositeSum (d : Pair → ℝ) : Split → ℝ :=
  ![d 0 + d 5, d 1 + d 4, d 2 + d 3]

def starDen (v : Pair → ℝ) : ℝ :=
  oppositeVar v 0 * oppositeVar v 1 +
  oppositeVar v 0 * oppositeVar v 2 +
  oppositeVar v 1 * oppositeVar v 2

def flux (v d : Pair → ℝ) : Split → ℝ :=
  ![(oppositeVar v 2 * (oppositeSum d 0 - oppositeSum d 1) +
       oppositeVar v 1 * (oppositeSum d 0 - oppositeSum d 2)) / starDen v,
    (oppositeVar v 2 * (oppositeSum d 1 - oppositeSum d 0) +
       oppositeVar v 0 * (oppositeSum d 1 - oppositeSum d 2)) / starDen v,
    (oppositeVar v 1 * (oppositeSum d 2 - oppositeSum d 0) +
       oppositeVar v 0 * (oppositeSum d 2 - oppositeSum d 1)) / starDen v]

def projected (v d : Pair → ℝ) (p : Pair) : ℝ :=
  d p - v p * flux v d (pairClass p)

def fitStar (v d : Pair → ℝ) : Leaf → ℝ :=
  let q := projected v d
  let x₀ := (q 0 + q 1 - q 3) / 2
  ![x₀, q 0 - x₀, q 1 - x₀, q 2 - x₀]

def starScore (v d : Pair → ℝ) : ℝ :=
  (oppositeVar v 1 * oppositeVar v 2 * oppositeSum d 0 +
   oppositeVar v 0 * oppositeVar v 2 * oppositeSum d 1 +
   oppositeVar v 0 * oppositeVar v 1 * oppositeSum d 2) / starDen v

def cutVector : Split → Pair → ℝ :=
  ![![0, 1, 1, 1, 1, 0], ![1, 0, 1, 1, 0, 1], ![1, 1, 0, 0, 1, 1]]

def quartet (b : Leaf → ℝ) (h : ℝ) (s : Split) (p : Pair) : ℝ :=
  predict starMatrix b p + h * cutVector s p

def starGapNumerator (v : Pair → ℝ) : Split → ℝ :=
  ![oppositeVar v 0 * (oppositeVar v 1 + oppositeVar v 2) -
       oppositeVar v 1 * oppositeVar v 2,
    oppositeVar v 1 * (oppositeVar v 0 + oppositeVar v 2) -
       oppositeVar v 0 * oppositeVar v 2,
    oppositeVar v 2 * (oppositeVar v 0 + oppositeVar v 1) -
       oppositeVar v 0 * oppositeVar v 1]

def StarSafe (v : Pair → ℝ) : Prop := ∀ s, 0 ≤ starGapNumerator v s

def objectVariance (w : Leaf → ℝ) (p : Pair) : ℝ :=
  (w (leftEnd p) * w (rightEnd p))⁻¹

def familyWeights (r : ℝ) : Leaf → ℝ := ![1, r, r, r ^ 2]
def familyDen (r : ℝ) : ℝ := r ^ 2 + 4 * r + 1
def familyShift (r : ℝ) : Leaf → ℝ :=
  ![(-r ^ 2 + 2 * r + 1) / familyDen r,
    2 * r / familyDen r,
    2 * r / familyDen r,
    (r ^ 2 + 2 * r - 1) / familyDen r]
def familyFit (r : ℝ) (b : Leaf → ℝ) (h : ℝ) (i : Leaf) : ℝ :=
  b i + h * familyShift r i

def productA (w : Leaf → ℝ) : ℝ := w 0 * w 1 + w 2 * w 3
def productB (w : Leaf → ℝ) : ℝ := w 0 * w 2 + w 1 * w 3
def productC (w : Leaf → ℝ) : ℝ := w 0 * w 3 + w 1 * w 2

def objectGap (w : Leaf → ℝ) : Split → ℝ :=
  ![productA w * (productB w + productC w) - productB w * productC w,
    productB w * (productA w + productC w) - productA w * productC w,
    productC w * (productA w + productB w) - productA w * productB w]

def familyResidual (r : ℝ) : Leaf → Leaf → ℝ :=
  ![![0, 2 * r ^ 2 / familyDen r, 2 * r ^ 2 / familyDen r, -4 * r / familyDen r],
    ![2 * r ^ 2 / familyDen r, 0, -4 * r / familyDen r, 2 / familyDen r],
    ![2 * r ^ 2 / familyDen r, -4 * r / familyDen r, 0, 2 / familyDen r],
    ![-4 * r / familyDen r, 2 / familyDen r, 2 / familyDen r, 0]]

def groupMass {X : Type*} [Fintype X] (g : X → Leaf) (w : X → ℝ) (i : Leaf) : ℝ :=
  ∑ x, if g x = i then w x else 0

def cutCoeff {X : Type*} [DecidableEq X] (S : Finset X) (p : X × X) : ℝ :=
  if (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S) then 1 else 0

def groupSet {X : Type*} [Fintype X] [DecidableEq X] (g : X → Leaf) (i : Leaf) : Finset X :=
  Finset.univ.filter (fun x => g x = i)

def decoratedMatrix {X E : Type*} [Fintype X] [DecidableEq X]
    (g : X → Leaf) (S : E → Finset X) (p : X × X) : Sum Leaf E → ℝ
  | .inl i => cutCoeff (groupSet g i) p
  | .inr e => cutCoeff (S e) p

def macroSide : Leaf → Bool := ![false, true, true, false]
def macroCut (i j : Leaf) : ℝ := if macroSide i = macroSide j then 0 else 1

def graftData {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E]
    (g : X → Leaf) (S : E → Finset X) (base : Sum Leaf E → ℝ)
    (h : ℝ) (p : X × X) : ℝ :=
  predict (decoratedMatrix g S) base p + h * macroCut (g p.1) (g p.2)

def graftFit {E : Type*} (r : ℝ) (base : Sum Leaf E → ℝ) (h : ℝ) : Sum Leaf E → ℝ
  | .inl i => base (.inl i) + h * familyShift r i
  | .inr e => base (.inr e)

end NonbinaryME

namespace NonbinaryME

abbrev BinaryEdge := Fin 5

def binaryMatrix (s : Split) (p : Pair) : BinaryEdge → ℝ :=
  ![starMatrix p 0, starMatrix p 1, starMatrix p 2, starMatrix p 3,
    cutVector s p]

def binaryDen (v : Pair → ℝ) : Split → ℝ :=
  ![oppositeVar v 1 + oppositeVar v 2,
    oppositeVar v 0 + oppositeVar v 2,
    oppositeVar v 0 + oppositeVar v 1]

def binaryFlux (v d : Pair → ℝ) : Split → Split → ℝ :=
  ![![0, (oppositeSum d 1 - oppositeSum d 2) / binaryDen v 0,
         -(oppositeSum d 1 - oppositeSum d 2) / binaryDen v 0],
    ![(oppositeSum d 0 - oppositeSum d 2) / binaryDen v 1, 0,
         -(oppositeSum d 0 - oppositeSum d 2) / binaryDen v 1],
    ![(oppositeSum d 0 - oppositeSum d 1) / binaryDen v 2,
         -(oppositeSum d 0 - oppositeSum d 1) / binaryDen v 2, 0]]

def binaryProjected (v d : Pair → ℝ) (s : Split) (p : Pair) : ℝ :=
  d p - v p * binaryFlux v d s (pairClass p)

def BinaryRelation (s : Split) (q : Pair → ℝ) : Prop :=
  (![oppositeSum q 1 = oppositeSum q 2,
     oppositeSum q 0 = oppositeSum q 2,
     oppositeSum q 0 = oppositeSum q 1] : Split → Prop) s

def binaryReconstruct (s : Split) (q : Pair → ℝ) : BinaryEdge → ℝ :=
  ![![(q 0 + q 1 - q 3) / 2, (q 0 - q 1 + q 3) / 2,
      (q 5 + q 1 - q 2) / 2, (q 5 - q 1 + q 2) / 2,
      (q 1 + q 4 - q 0 - q 5) / 2],
    ![(q 1 + q 0 - q 3) / 2, (q 4 + q 0 - q 2) / 2,
      (q 1 - q 0 + q 3) / 2, (q 4 - q 0 + q 2) / 2,
      (q 0 + q 5 - q 1 - q 4) / 2],
    ![(q 2 + q 0 - q 4) / 2, (q 3 + q 0 - q 1) / 2,
      (q 3 - q 0 + q 1) / 2, (q 2 - q 0 + q 4) / 2,
      (q 0 + q 5 - q 2 - q 3) / 2]] s

def fitBinary (v d : Pair → ℝ) (s : Split) : BinaryEdge → ℝ :=
  binaryReconstruct s (binaryProjected v d s)

def binaryScore (v d : Pair → ℝ) : Split → ℝ :=
  ![oppositeSum d 0 / 2 +
      (oppositeVar v 2 * oppositeSum d 1 + oppositeVar v 1 * oppositeSum d 2) /
        (2 * binaryDen v 0),
    oppositeSum d 1 / 2 +
      (oppositeVar v 2 * oppositeSum d 0 + oppositeVar v 0 * oppositeSum d 2) /
        (2 * binaryDen v 1),
    oppositeSum d 2 / 2 +
      (oppositeVar v 1 * oppositeSum d 0 + oppositeVar v 0 * oppositeSum d 1) /
        (2 * binaryDen v 2)]

def quartetContrast (d : Pair → ℝ) : ℝ :=
  2 * (d 2 + d 3) - (d 0 + d 1 + d 4 + d 5)

end NonbinaryME

namespace NonbinaryME

def NonnegativeMinimizes {P E : Type*} [Fintype P] [Fintype E]
    (w d : P → ℝ) (M : P → E → ℝ) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ y, (∀ e, 0 ≤ y e) → loss w d M x ≤ loss w d M y

def constrainedWitness : BinaryEdge → ℝ :=
  ![26 / 33, 41 / 33, 41 / 33, 56 / 33, 0]

end NonbinaryME

namespace NonbinaryMEChallenge

open NonbinaryME

/-- Lemma 1: actual unique star minimizer. Intentional specification hole. -/
theorem fitStar_spec (v d : Pair → ℝ) (hv : ∀ p, 0 < v p) :
    Minimizes (fun p => (v p)⁻¹) d starMatrix (fitStar v d) ∧
    ∀ y, loss (fun p => (v p)⁻¹) d starMatrix y =
      loss (fun p => (v p)⁻¹) d starMatrix (fitStar v d) → y = fitStar v d := by
  sorry

/-- Lemma 1: star total score. Intentional specification hole. -/
theorem fitStar_total (v d : Pair → ℝ) (hv : ∀ p, 0 < v p) :
    total (fitStar v d) = starScore v d := by
  sorry

/-- Lemma 1: actual unique binary minimizer. Intentional specification hole. -/
theorem fitBinary_spec (v d : Pair → ℝ) (hv : ∀ p, 0 < v p) (s : Split) :
    Minimizes (fun p => (v p)⁻¹) d (binaryMatrix s) (fitBinary v d s) ∧
    ∀ y, loss (fun p => (v p)⁻¹) d (binaryMatrix s) y =
      loss (fun p => (v p)⁻¹) d (binaryMatrix s) (fitBinary v d s) →
      y = fitBinary v d s := by
  sorry

/-- Lemma 1: binary total score. Intentional specification hole. -/
theorem fitBinary_total (v d : Pair → ℝ) (hv : ∀ p, 0 < v p)
    (s : Split) : total (fitBinary v d s) = binaryScore v d s := by
  sorry

/-- Theorem 2: all quartet candidates. Intentional specification hole. -/
theorem full_quartet_classification (v : Pair → ℝ) (hv : ∀ p, 0 < v p)
    (b : Leaf → ℝ) (h : ℝ) (hh : 0 < h) (t : Split) :
    total (fitBinary v (quartet b h t) t) = total b + h ∧
    (∀ s, s ≠ t → total b + h < total (fitBinary v (quartet b h t) s)) ∧
    (total (fitStar v (quartet b h t)) < total b + h ↔
      starGapNumerator v t < 0) := by
  sorry

/-- Theorem 2: safe-star criterion. Intentional specification hole. -/
theorem star_safe_iff (v : Pair → ℝ) (hv : ∀ p, 0 < v p) :
    StarSafe v ↔ ∀ (b : Leaf → ℝ) (h : ℝ), 0 < h → ∀ s,
      total b + h ≤ total (fitStar v (quartet b h s)) := by
  sorry

/-- Theorem 3: ordered weights. Intentional specification hole. -/
theorem ordered_star_safe_iff (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    StarSafe (objectVariance ![a, b, c, d]) ↔
      (a * b + c * d) * (a * c + b * d) ≤
        (a * d + b * c) * ((a * b + c * d) + (a * c + b * d)) := by
  sorry

/-- Theorem 3: universal safe range. Intentional specification hole. -/
theorem weight_range_safe (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hbound : (a + d) ^ 2 ≤ 16 * a * d) :
    StarSafe (objectVariance ![a, b, c, d]) := by
  sorry

/-- Theorem 3: sharpness of the range. Intentional specification hole. -/
theorem family_range_sharp (r : ℝ) (hr : 1 ≤ r) :
    ((1 + r ^ 2) ^ 2 ≤ 16 * r ^ 2 ↔ r ^ 2 - 4 * r + 1 ≤ 0) ∧
    (0 < r ^ 2 - 4 * r + 1 →
      ¬StarSafe (objectVariance (familyWeights r))) := by
  sorry

/-- Theorem 4: positive family. Intentional specification hole. -/
theorem positive_family (r : ℝ) (hr : 4 ≤ r) (b : Leaf → ℝ)
    (h : ℝ) (hh : 0 < h) (hb : ∀ i, h ≤ b i) :
    Minimizes (fun p => (objectVariance (familyWeights r) p)⁻¹)
      (quartet b h 2) starMatrix (familyFit r b h) ∧
    (∀ i, 0 < familyFit r b h i) ∧
    total (familyFit r b h) = total b + 8 * r * h / familyDen r ∧
    total (familyFit r b h) < total b + h := by
  sorry

/-- Theorem 4: vanishing internal-edge multiplier. Intentional specification hole. -/
theorem arbitrarily_small_multiplier (eps : ℝ) (heps : 0 < eps) :
    ∃ r : ℝ, 4 ≤ r ∧ 0 < 8 * r / familyDen r ∧ 8 * r / familyDen r < eps := by
  sorry

/-- Theorem 4: rational positive witness. Intentional specification hole. -/
theorem rational_witness :
    let w := familyWeights 4
    let b : Leaf → ℝ := fun _ => 1
    let d := quartet b 1 2
    let x : Leaf → ℝ := ![26 / 33, 41 / 33, 41 / 33, 56 / 33]
    Minimizes (fun p => (objectVariance w p)⁻¹) d starMatrix x ∧
    (∀ i, 0 < x i) ∧ total x = 164 / 33 ∧ total x < total b + 1 := by
  sorry

/-- Theorem 5: four-block extension. Intentional specification hole. -/
theorem positive_grafted_obstruction {X E : Type*} [Fintype X]
    [DecidableEq X] [Fintype E]
    (g : X → Leaf) (w : X → ℝ) (S : E → Finset X)
    (base : Sum Leaf E → ℝ) (r : ℝ) (hr : 4 ≤ r) (h : ℝ) (hh : 0 < h)
    (hw : ∀ x, 0 < w x)
    (hm : ∀ i, groupMass g w i = familyWeights r i)
    (hs : ∀ e, ∃ i, ∀ x ∈ S e, g x = i)
    (hb : ∀ i, h ≤ base (.inl i)) (he : ∀ e, 0 < base (.inr e)) :
    Minimizes (fun p : X × X => w p.1 * w p.2)
      (graftData g S base h) (decoratedMatrix g S) (graftFit r base h) ∧
    (∀ e, 0 < graftFit r base h e) ∧
    total (graftFit r base h) = total base + 8 * r * h / familyDen r ∧
    total (graftFit r base h) < total base + h := by
  sorry

/-- Theorem 6: exact score contrast. Intentional specification hole. -/
theorem witness_score_identity (d : Pair → ℝ) :
    total (fitStar (objectVariance (familyWeights 4)) d) -
      total (fitBinary (objectVariance (familyWeights 4)) d 2) =
        quartetContrast d / 132 := by
  sorry

/-- Theorem 6: open robustness radius. Intentional specification hole. -/
theorem witness_score_robust (b : Leaf → ℝ) (h eps : ℝ)
    (hh : 0 < h) (heps : 0 ≤ eps) (hsmall : eps < h / 2)
    (e : Pair → ℝ) (he : ∀ p, |e p| ≤ eps) :
    total (fitStar (objectVariance (familyWeights 4))
      (fun p => quartet b h 2 p + e p)) <
    total (fitBinary (objectVariance (familyWeights 4))
      (fun p => quartet b h 2 p + e p) 2) := by
  sorry

/-- Theorem 6: sharp boundary. Intentional specification hole. -/
theorem witness_score_boundary (b : Leaf → ℝ) (h : ℝ) :
    let e : Pair → ℝ := ![-h/2, -h/2, h/2, h/2, -h/2, -h/2]
    total (fitStar (objectVariance (familyWeights 4))
      (fun p => quartet b h 2 p + e p)) =
    total (fitBinary (objectVariance (familyWeights 4))
      (fun p => quartet b h 2 p + e p) 2) := by
  sorry

/-- Theorem 7: constrained loss certificate. Intentional specification hole. -/
theorem constrained_loss_gap (s : Split) (hs : s ≠ 2) (y : BinaryEdge → ℝ) :
    loss (fun p => (objectVariance (familyWeights 4) p)⁻¹)
      (quartet (fun _ => 1) 1 2) (binaryMatrix s) y -
    loss (fun p => (objectVariance (familyWeights 4) p)⁻¹)
      (quartet (fun _ => 1) 1 2) (binaryMatrix s) constrainedWitness =
      (∑ p, (objectVariance (familyWeights 4) p)⁻¹ *
        (predict (binaryMatrix s) y p -
         predict (binaryMatrix s) constrainedWitness p) ^ 2) +
        (512 / 33 : ℝ) * y 4 := by
  sorry

/-- Theorem 7: wrong binary NNLS fits. Intentional specification hole. -/
theorem nonnegative_binary_witness (s : Split) (hs : s ≠ 2) :
    NonnegativeMinimizes (fun p => (objectVariance (familyWeights 4) p)⁻¹)
      (quartet (fun _ => 1) 1 2) (binaryMatrix s) constrainedWitness ∧
    total constrainedWitness = (164 / 33 : ℝ) ∧ total constrainedWitness < 5 := by
  sorry

end NonbinaryMEChallenge
