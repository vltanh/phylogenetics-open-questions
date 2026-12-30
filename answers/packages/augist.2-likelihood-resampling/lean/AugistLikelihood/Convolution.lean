module

public import AugistLikelihood.Projective

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace AugistLikelihood

variable {C : Type*}

/-- `lem:regroup` Grouping preserves expectations after normalization. -/
theorem expectRegroup {I : Type*} (s : Finset I) (q : I → ℝ) (v : I → C → ℝ)
    (f : (C → ℝ) → ℝ) :
    expectRows (regroup s q v) f = ∑ i ∈ s, q i * f (normalize (v i)) := by
  simp only [expectRows, regroup, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp [ite_mul, mem_image_of_mem _ hi]

/-- `lem:combine` Convolution integrates over the product of the grouped supports. -/
theorem expectProduct (left right : Rows C) (f : (C → ℝ) → ℝ) :
    expectRows (convolve left right) f =
    expectRows left fun a => expectRows right fun b => f (normalize (multiply a b)) := by
  rw [convolve, expectRegroup, sum_product]
  simp only [expectRows, mul_sum, mul_assoc]

/-- `thm:grouped` The normalized product has the same masses with either per-locus representation. -/
theorem groupedReplicateLaw {C G H : Type*} [Fintype C] [Nonempty C]
    [Fintype G] [Fintype H] (p : G → ℝ) (q : H → ℝ)
    (row : G → C → ℝ) (next : H → C → ℝ) (v : C → ℝ)
    (hr : ∀ g c, 0 ≤ row g c) (hn : ∀ h c, 0 ≤ next h c) :
    groupedDraw p q row next v = productDraw p q row next v := by
  classical
  let X := regroup univ p row
  let Y := regroup univ q next
  let f : (C → ℝ) → ℝ := fun x => if x = v then 1 else 0
  have h := expectProduct X Y f
  simp only [X, Y, expectRegroup] at h
  rw [convolve, expectRegroup, sum_product] at h
  have lhs : groupedDraw p q row next v =
      ∑ a ∈ X.support, ∑ b ∈ Y.support, X.weight a * Y.weight b *
        f (normalize (multiply a b)) := by
    simp [groupedDraw, X, Y, regroup, likelihoodAtoms, fiberWeight, f]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    split_ifs <;> rfl
  rw [lhs, h]
  simp [productDraw, f, mul_sum, normalizeProduct _ _ (hr _) (hn _)]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl

variable [Fintype C] [Nonempty C] {G : Type*} [Fintype G]

omit [Fintype C] [Nonempty C] in
lemma raw_congr (ls : List (Locus C G)) (f g : (C → ℝ) → ℝ)
    (h : ∀ a, (∀ i, 0 ≤ a i) → f a = g a) :
    rawDraw ls f = rawDraw ls g := by
  induction ls generalizing f g with
  | nil => exact h _ (fun _ => zero_le_one)
  | cons l ls ih =>
    rw [rawDraw, rawDraw]
    refine sum_congr rfl fun i _ => congrArg _ (ih _ _ ?_)
    exact fun a ha => h _ fun c => mul_nonneg (l.rowNonneg i c) (ha c)

/-- `thm:resample` All finite independent draws with regrouping after every locus. -/
theorem replicateLaw (ls : List (Locus C G)) (f : (C → ℝ) → ℝ) :
    expectRows (compact ls) f = rawDraw ls (fun a => f (normalize a)) := by
  induction ls generalizing f with
  | nil =>
    have ho : scorePeak (fun _ : C => 1) = 1 := by
      obtain ⟨i,hi⟩ := peak_witness (fun _ : C => 1)
      exact hi.symm
    have he : normalize (fun _ : C => 1) = fun _ => 1 := by
      funext i
      rw [normalize, ho, div_one]
    simp [rawDraw, compact, expectRows, he]
  | cons l ls ih =>
    rw [compact, expectProduct, expectRegroup, rawDraw]
    refine sum_congr rfl fun i _ => ?_
    rw [ih]
    refine congrArg _ (raw_congr _ _ _ ?_)
    exact fun a ha => congrArg f (normalizeProduct _ _ (l.rowNonneg i) ha)

omit [Fintype C] [Nonempty C] in
lemma raw_mass (ls : List (Locus C G)) :
    rawDraw ls (fun _ => 1) = 1 := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [rawDraw, ih, l.total]

omit [Fintype C] [Nonempty C] in
lemma raw_nonneg (ls : List (Locus C G)) (f : (C → ℝ) → ℝ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ rawDraw ls f := by
  induction ls generalizing f with
  | nil => exact hf _
  | cons l ls ih =>
    exact sum_nonneg fun i _ => mul_nonneg (l.massNonneg i) (ih _ (fun _ => hf _))

/-- `lem:unit` The compact score distribution has unit mass and nonnegative expectations. -/
theorem replicateMass (ls : List (Locus C G)) :
    (∑ a ∈ (compact ls).support, (compact ls).weight a) = 1 ∧
    ∀ f : (C → ℝ) → ℝ, (∀ a, 0 ≤ f a) → 0 ≤ expectRows (compact ls) f := by
  constructor
  · simpa [expectRows, raw_mass] using replicateLaw ls (fun _ => 1)
  · intro f hf
    rw [replicateLaw]
    exact raw_nonneg _ _ fun _ => hf _

end AugistLikelihood
